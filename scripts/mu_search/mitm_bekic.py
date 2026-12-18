"""
Meet-in-the-middle synthesizer and end-to-end replicator for hybrid (unfold + mu-ext)
Bekic refutations of order-n Hagemann-Mitschke (HM_n, i.e. (n+1)-permutability).

Uses exact inverse-image layer propagation over the confluent, terminating HM_n TRS
(via C-accelerated `termstore.py`) to avoid brute-forcing depth-d term spaces:
  - n = 1 (2-permutability, Plotkin-Simpson):   k = 2, topology U,   depth 1
  - n = 2 (3-permutability, Plotkin-Selinger):  k = 2, topology U,   depth 1
  - n = 3 (4-permutability, Inconsistency_N3):  k = 4, topology UEU, depth 2
  - n >= 4 (5-permutability and higher):        k = 2^(n-1), balanced Strahler tree

Usage:
  python3 mitm_bekic.py --replicate [--rocq-dir /tmp/hm_repl] [--full]
  python3 mitm_bekic.py --n 3 --depth 2 [--mirror | --asymmetric] [--full] [--rocq OUT.v]
"""
import argparse
import os
import pickle
import shutil
import subprocess
import sys
import tempfile
import time

from rcount_paths import path_links
from termstore import TermStore
import egraph_fast as E
import gen_rocq


def show(t):
    if isinstance(t, str):
        return t
    return f"M{t[0]}({show(t[1])},{show(t[2])},{show(t[3])})"


def term_size(t):
    if isinstance(t, str):
        return 1
    return 1 + term_size(t[1]) + term_size(t[2]) + term_size(t[3])


def balanced_topology(n):
    """Strahler-minimal balanced path topology for order n: k = 2^(n-1) components (k=2 for n=1)."""
    if n <= 2:
        return 2, 'U', (0,)
    k = 1 << (n - 1)
    # Alternating U, E, U, E, ..., U (k-1 edges)
    types = ''.join('U' if i % 2 == 0 else 'E' for i in range(k - 1))
    # Merge bottom-up by binary tree levels (order[edge_idx] = merge time)
    order = [0] * (k - 1)
    t = 0
    step = 2
    offset = 0
    while offset < k - 1:
        for idx in range(offset, k - 1, step):
            order[idx] = t
            t += 1
        offset = step - 1
        step *= 2
    return k, types, tuple(order)


def canonical_slot1(n, k):
    """Universal slot-1 bodies for any n >= 1, k >= 2 (endpoint w at A1, a at Ak)."""
    if n == 1:
        # M1(a1, a1, a2) = a2 on U12; M1(w, a, a) = w at A1; a at A2.
        return [(1, 'w', 'a1', 'a2')] + ['a2'] * (k - 1)
    return [(1, 'w', 'a1', 'a2'), (2, 'a1', 'a2', 'a2')] + ['a1'] * (k - 2)


def _blocks_vmap(blocks, k, vidx, w_target=None):
    """Build a TermStore variable map collapsing each block to its smallest representative."""
    m = list(range(len(vidx)))
    for bl in blocks:
        rep = min(bl)
        rep_id = vidx[f'a{rep + 1}']
        for j in bl:
            m[vidx[f'a{j + 1}']] = rep_id
    if w_target is not None:
        m[vidx['w']] = m[vidx[f'a{w_target + 1}']]
    return m


def _check_system_free(ts, vidx, slot1, slot2, links, k):
    """Exact free-algebra verification of all links and endpoints in TermStore."""
    w_id = vidx['w']
    a1_id = vidx['a1']
    alleq = list(range(len(vidx)))
    for j in range(k):
        alleq[vidx[f'a{j + 1}']] = a1_id

    s1_ids = [ts.intern(t, vidx) for t in slot1]
    s2_ids = [ts.intern(t, vidx) for t in slot2]

    # Endpoints: A1 -> (w, w), Ak -> (a1, w)
    if list(ts.subst([s1_ids[0], s2_ids[0]], alleq)) != [w_id, w_id]:
        return False
    if list(ts.subst([s1_ids[k - 1], s2_ids[k - 1]], alleq)) != [a1_id, w_id]:
        return False

    for typ, p, q, blocks in links:
        mp = _blocks_vmap(blocks, k, vidx, w_target=p if typ == 'U' else None)
        mq = _blocks_vmap(blocks, k, vidx, w_target=q if typ == 'U' else None)
        for s_ids in (s1_ids, s2_ids):
            if ts.subst([s_ids[p]], mp)[0] != ts.subst([s_ids[q]], mq)[0]:
                return False
    return True


def verify_egraph(slot1, slot2, n, control=True):
    """Independently verify that the Bekic system derives RFD in egraph_fast at order n (and not n+1)."""
    k = len(slot2)

    def to_db(t, env):
        if isinstance(t, str):
            return env[t]
        return E.M(t[0], to_db(t[1], env), to_db(t[2], env), to_db(t[3], env))

    def body(j, args):
        env = {f'a{m + 1}': E.shift(args[m], 1) for m in range(k)}
        env['w'] = E.b(0)
        return E.mu(E.F(to_db(slot1[j], env), to_db(slot2[j], env)))

    def solve(j, prefix):
        pre = [E.shift(p, 1) for p in prefix] + [E.b(0)]
        rest = []
        for m in range(j + 1, k):
            rest.append(solve(m, pre + rest))
        return E.mu(body(j, pre + rest))

    A = [solve(0, [])]
    for j in range(1, k):
        A.append(solve(j, A[:]))

    orders = [n, n + 1] if control else [n]
    out = {}
    for nn in orders:
        eg = E.EGraph(n=nn, max_gen=9, max_nodes=1_000_000)
        ids = [eg.insert(t) for t in A]
        D = E.diag_of(lambda u, v: E.F(u, v))
        d = eg.insert(D)
        r = eg.insert(E.mu(E.F(E.shift(D, 1), E.b(0))))
        res = eg.saturate(max_rounds=60, stop=lambda g: g.eq(d, r))
        out[nn] = {
            'rfd': eg.eq(d, r),
            'merged': all(eg.eq(ids[0], i) for i in ids),
            'nodes': len(eg.hc),
            'status': res,
        }
    return out


def synthesize(n, k=None, types=None, order=None, depth=None,
               mirror=False, one_var_top=True, max_out=2_000_000, verbose=True):
    """
    Exact inverse-image meet-in-the-middle synthesis for a path-shaped hybrid Bekic system.
    Splits the chain across the central link (edge mid-1 between component mid-1 and mid).
    """
    t0 = time.time()
    if k is None:
        k, types, order = balanced_topology(n)
    if depth is None:
        depth = 1 if n <= 2 else 2

    links = path_links(k, types, order)
    # Build edge lookup by position e = 0..k-2 (connecting component e and e+1)
    edge_info = {}
    for typ, p, q, blocks in links:
        assert q == p + 1
        edge_info[p] = (typ, p, q, blocks)

    # In mirror mode, drop cross-half merges from each half's internal edges so halves are exact duals
    mid = k // 2
    if mirror:
        # Left half uses components 0..mid-1; edges 0..mid-2 only know merges strictly inside left half
        # Right half is the exact mirror dual, joining at edge mid-1.
        left_types = types[:mid - 1]
        left_order = [e for e in order if e < mid - 1]
        left_sub = path_links(mid, left_types, left_order) if mid > 1 else []
        for typ, p, q, bl in left_sub:
            full_bl = [tuple(b) for b in bl] + [(j,) for j in range(mid, k)]
            edge_info[p] = (typ, p, q, full_bl)

    vnames = ['w'] + [f'a{j + 1}' for j in range(k)]
    vidx = {v: i for i, v in enumerate(vnames)}
    ts = TermStore(n, len(vnames), cap_log=22)

    # Build child pool D_{depth-1}
    if depth == 1:
        pool = list(range(len(vnames)))
    elif depth == 2:
        pool = ts.gen_depth1(range(len(vnames)))
    else:
        raise ValueError(f"depth={depth} not directly supported in one-step pool; use depth 1 or 2")

    w_id = vidx['w']
    alleq = list(range(len(vnames)))
    for j in range(k):
        alleq[vidx[f'a{j + 1}']] = vidx['a1']

    # --- Left chain: components 0 .. mid-1 ---
    left_layers = []
    cur_targets = [w_id]
    cur_in_map = alleq
    for c in range(mid):
        typ, p, q, blocks = edge_info[c]
        out_map = _blocks_vmap(blocks, k, vidx, w_target=p if typ == 'U' else None)
        ot, ow, os_ = ts.propagate_layer(
            pool, cur_in_map, out_map, cur_targets,
            one_var_top=(one_var_top and depth >= 2), max_out=max_out,
        )
        left_layers.append((ot, ow, os_))
        if verbose:
            print(f"  [L A{c+1}] -> {len(ot):7d} targets (store {ts.size()}, {time.time()-t0:.3f}s)", flush=True)
        cur_targets = ot
        cur_in_map = _blocks_vmap(blocks, k, vidx, w_target=q if typ == 'U' else None)

    left_bridges, _, _ = left_layers[-1]
    left_map = {int(b): idx for idx, b in enumerate(left_bridges)}

    def trace_left(idx):
        wits = []
        target = int(left_layers[-1][0][idx])
        # walk backwards
        cur_idx = idx
        for layer_i in range(mid - 1, -1, -1):
            ot, ow, os_ = left_layers[layer_i]
            wits.append(ts.to_tuple(int(ow[cur_idx]), vnames))
            if layer_i > 0:
                prev_t = int(os_[cur_idx])
                prev_ot = left_layers[layer_i - 1][0]
                # index lookup
                cur_idx = left_idx_maps[layer_i - 1][prev_t]
        wits.reverse()
        return wits

    left_idx_maps = [{int(t): i for i, t in enumerate(layer[0])} for layer in left_layers]

    hits = []
    if mirror:
        # Mirror map: w -> w, a_j -> a_{k+1-j}
        m_vmap = list(range(len(vnames)))
        for j in range(k):
            m_vmap[vidx[f'a{j + 1}']] = vidx[f'a{k - j}']

        # Bridge mirror map: on the central link's canonical representatives, mirror swaps left-block reps <-> right-block reps
        _, _, _, cblocks = edge_info[mid - 1]
        # Build canonical map after mirroring variables
        post_canon = _blocks_vmap(cblocks, k, vidx, w_target=None)
        bridge_m_vmap = [post_canon[m_vmap[i]] for i in range(len(vnames))]
        mirrored = ts.mirror(left_bridges, bridge_m_vmap)

        for l_idx, mb in enumerate(mirrored):
            r_idx = left_map.get(int(mb))
            if r_idx is not None:
                l_wits = trace_left(l_idx)
                u_wits = trace_left(r_idx)
                # Mirror u_wits back into components k..mid+1
                def mirror_tup(t):
                    if isinstance(t, str):
                        return vnames[m_vmap[vidx[t]]]
                    return (n + 1 - t[0], mirror_tup(t[3]), mirror_tup(t[2]), mirror_tup(t[1]))
                r_wits = [mirror_tup(t) for t in reversed(u_wits)]
                hits.append(l_wits + r_wits)
    else:
        # --- Right chain: components k-1 down to mid ---
        right_layers = []
        cur_targets = [w_id]
        cur_in_map = alleq
        for c in range(k - 1, mid - 1, -1):
            typ, p, q, blocks = edge_info[c - 1]
            out_map = _blocks_vmap(blocks, k, vidx, w_target=q if typ == 'U' else None)
            ot, ow, os_ = ts.propagate_layer(
                pool, cur_in_map, out_map, cur_targets,
                one_var_top=(one_var_top and depth >= 2), max_out=max_out,
            )
            right_layers.append((ot, ow, os_))
            if verbose:
                print(f"  [R A{c+1}] -> {len(ot):7d} targets (store {ts.size()}, {time.time()-t0:.3f}s)", flush=True)
            cur_targets = ot
            cur_in_map = _blocks_vmap(blocks, k, vidx, w_target=p if typ == 'U' else None)

        right_idx_maps = [{int(t): i for i, t in enumerate(layer[0])} for layer in right_layers]
        right_bridges = right_layers[-1][0]

        def trace_right(idx):
            wits = []
            cur_idx = idx
            for layer_i in range(len(right_layers) - 1, -1, -1):
                ot, ow, os_ = right_layers[layer_i]
                wits.append(ts.to_tuple(int(ow[cur_idx]), vnames))
                if layer_i > 0:
                    prev_t = int(os_[cur_idx])
                    cur_idx = right_idx_maps[layer_i - 1][prev_t]
            # wits is ordered from A_{mid+1} to A_k
            return wits

        for r_idx, rb in enumerate(right_bridges):
            l_idx = left_map.get(int(rb))
            if l_idx is not None:
                hits.append(trace_left(l_idx) + trace_right(r_idx))

    dt = time.time() - t0
    slot1 = canonical_slot1(n, k)
    # Sort hits by total AST size so the cleanest witness comes first
    hits.sort(key=lambda sol: sum(term_size(x) for x in sol))
    valid_hits = [sol for sol in hits if _check_system_free(ts, vidx, slot1, sol, links, k)]
    if verbose:
        print(f"  n={n} k={k} types={types} depth={depth} mirror={mirror} backend={ts.backend}: "
              f"{len(valid_hits)} valid bridge hits in {dt*1000:.1f} ms", flush=True)
    gen_links = [(typ, p + 1, q + 1) for _, (typ, p, q, _) in sorted(zip(order, links))]
    return {
        'n': n, 'k': k, 'types': types, 'order': order,
        'slot1': slot1, 'hits': valid_hits, 'links': gen_links,
        'elapsed_s': dt, 'backend': ts.backend,
    }


def emit_and_check_rocq(res, out_v, compile_rocq=True):
    """Write a standalone Rocq proof for the cleanest witness and optionally compile it."""
    sol = res['hits'][0]
    n = res['n']
    src = gen_rocq.gen(res['slot1'], sol, res['links'], n, f'HM{n}_Proof')
    with open(out_v, 'w') as f:
        f.write(src)
    if not compile_rocq:
        return True, None
    rocq = shutil.which('rocq')
    if not rocq:
        return None, 'rocq not in PATH'
    p = subprocess.run([rocq, 'compile', out_v], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    ok = (p.returncode == 0) and ('Closed under the global context' in p.stdout)
    return ok, (p.stdout + p.stderr).strip()


def replicate_all(rocq_dir=None, full=False):
    """End-to-end replication of inconsistency proofs for n = 1, 2, 3."""
    t_total = time.time()
    tmp_dir = None
    if rocq_dir is None:
        tmp_dir = tempfile.mkdtemp(prefix='hm_replicate_')
        rocq_dir = tmp_dir
    else:
        os.makedirs(rocq_dir, exist_ok=True)

    print(f"=== Replicating HM_n inconsistency proofs for n = 1, 2, 3 (one_var_top={not full}) ===\n", flush=True)
    all_ok = True
    for n in (1, 2, 3):
        print(f"--- Order n = {n} ({n + 1}-permutability) ---", flush=True)
        res = synthesize(n, one_var_top=(not full), verbose=True)
        if not res['hits']:
            print(f"  FAIL: no witness found for n={n}")
            all_ok = False
            continue
        best = res['hits'][0]
        print("  Cleanest witness (slot 2):", flush=True)
        for j, t in enumerate(best, 1):
            print(f"    A{j}: {show(t)}", flush=True)

        eg_res = verify_egraph(res['slot1'], best, n, control=True)
        ok_eg = eg_res[n]['rfd'] and (not eg_res[n + 1]['rfd'])
        print(f"  egraph_fast check: n={n} RFD={eg_res[n]['rfd']} ({eg_res[n]['nodes']} nodes) | "
              f"control n={n+1} RFD={eg_res[n+1]['rfd']} ({eg_res[n+1]['nodes']} nodes)", flush=True)

        out_v = os.path.join(rocq_dir, f'HM{n}_Replicated.v')
        ok_rocq, msg = emit_and_check_rocq(res, out_v, compile_rocq=True)
        if ok_rocq is True:
            print(f"  Rocq verification: PASS (`Closed under the global context`, {out_v})", flush=True)
        elif ok_rocq is None:
            print(f"  Rocq verification: SKIPPED ({msg}); proof written to {out_v}", flush=True)
        else:
            print(f"  Rocq verification: FAIL\n{msg}", flush=True)
            all_ok = False
        all_ok = all_ok and ok_eg
        print(flush=True)

    if tmp_dir is not None:
        shutil.rmtree(tmp_dir, ignore_errors=True)
    print(f"=== Done in {time.time()-t_total:.2f}s | all checks passed: {all_ok} ===", flush=True)
    return all_ok


def main():
    ap = argparse.ArgumentParser(description='Meet-in-the-middle HM_n Bekic synthesizer & replicator')
    ap.add_argument('--replicate', action='store_true', help='Replicate and verify n=1,2,3 end-to-end (MITM + egraph + Rocq)')
    ap.add_argument('--rocq-dir', default=None, help='Directory to save generated .v files during --replicate')
    ap.add_argument('--n', type=int, default=3, help='HM order n')
    ap.add_argument('--k', type=int, default=None, help='Number of Bekic components (default: 2^(n-1))')
    ap.add_argument('--types', default=None, help='Link types string, e.g. UEU')
    ap.add_argument('--order', default=None, help='Comma-separated link order, e.g. 0,2,1')
    ap.add_argument('--depth', type=int, default=None, help='Body depth (1 or 2)')
    ap.add_argument('--mirror', action='store_true', help='Use mirror-duality across the central link')
    ap.add_argument('--full', action='store_true', help='Allow all 3 top-level args to be depth-1 (unrestricted depth 2)')
    ap.add_argument('--max-out', type=int, default=2_000_000, help='Cap on distinct targets per layer')
    ap.add_argument('--rocq', default=None, help='Write cleanest hit as a Rocq proof to this .v file and compile it')
    ap.add_argument('--save-pkl', default=None, help='Save cleanest hit as a pickle for gen_rocq.py / check_bekic_rfd.py')
    a = ap.parse_args()

    if a.replicate:
        sys.exit(0 if replicate_all(a.rocq_dir, full=a.full) else 1)

    order = tuple(int(x) for x in a.order.split(',')) if a.order else None
    res = synthesize(
        a.n, k=a.k, types=a.types, order=order, depth=a.depth,
        mirror=a.mirror, one_var_top=(not a.full), max_out=a.max_out, verbose=True,
    )
    if not res['hits']:
        sys.exit(1)
    best = res['hits'][0]
    print("Cleanest witness:")
    for j, (s1, s2) in enumerate(zip(res['slot1'], best), 1):
        print(f"  A{j}: ({show(s1)},  {show(s2)})")
    eg_res = verify_egraph(res['slot1'], best, a.n, control=True)
    print(f"egraph_fast: n={a.n} -> {eg_res[a.n]} | control n={a.n+1} -> {eg_res[a.n+1]}")
    if a.save_pkl:
        with open(a.save_pkl, 'wb') as f:
            pickle.dump({'slot1': res['slot1'], 'slot2': best, 'links': res['links']}, f)
        print("Saved pickle to", a.save_pkl)
    if a.rocq:
        ok, msg = emit_and_check_rocq(res, a.rocq, compile_rocq=True)
        print(f"Rocq ({a.rocq}): {'PASS' if ok else 'FAIL/SKIP'}")
        if not ok and msg:
            print(msg)


if __name__ == '__main__':
    main()
