"""
Linear-memory balanced E-tree lemma search for HM_n^mu (built on C-accelerated `termstore.py`).

Consolidates the rank-0 Bekic lemma catalog generator and the O(rows)-memory E-tree join
search for collapse derivations x = mu z. z from residual-diagonal lemmas:
    A = mu z. f(z, z) = mu z. f(q1(A, z), q2(A, z))

Shapes searched over four blocks P = (B1, B2), P' = (B3, B4):
    B : ((x E B1) E B2) E (B3 E B4)
    C : (x E (B1 E B2)) E (B3 E B4)
    D : ((B1 E B2) E (B3 E B4)) E x

Every join is computed via exact TermStore normal-form IDs and per-key OR aggregation
(no pairs materialized; memory O(form rows); zero third-party Python dependencies).

Usage:
  python3 lemma_tree_search.py --calibrate
  python3 lemma_tree_search.py --catalog-gen 3
  python3 lemma_tree_search.py --n 4 --catalog L1 --uatoms u,x,S,O
"""
import argparse
import itertools
import sys
import time
from array import array

from termstore import TermStore

VN = ['u', 'v', 'x', 'z', 'S', 'O', 'p', 'q', 'r', 's']
VI = {v: i for i, v in enumerate(VN)}


def generate_rank0_catalog(n):
    """
    Enumerate all distinct valid 1-step (rank-0) Bekic residual lemmas for order n:
      A = mu u. f(P1, P2), B = mu z. f(Q1, Q2)
      with P_i(a, a; u) = u, P_i[u:=a] =_HM Q_i[z:=b], yielding
      diag(f) = mu z. f(Q1(A, A, z), Q2(A, A, z)).
    """
    vnames = ['z', 'a', 'b']
    vi = {v: i for i, v in enumerate(vnames)}
    ts = TermStore(n, 3, cap_log=16)
    d1 = ts.gen_depth1([0, 1, 2])
    alleq = [0, 1, 1]   # a, b -> a; z -> z
    sub_a = [1, 1, 2]   # z -> a
    sub_b = [2, 1, 2]   # z -> b

    eq_img = ts.subst(d1, alleq)
    a_img = ts.subst(d1, sub_a)
    b_img = ts.subst(d1, sub_b)

    # P candidates: depth<=1 with P(a,a;z) = z; collect their U-images P[z:=a]
    p_u_imgs = {int(ai) for t, ei, ai in zip(d1, eq_img, a_img) if ei == 0}
    # Valid Q slots: depth<=1 with Q[z:=b] in p_u_imgs; normalize Q(a,a;z)
    q_res = sorted({int(ei) for t, ei, bi in zip(d1, eq_img, b_img) if int(bi) in p_u_imgs})
    out_names = ['z', 'A', 'A']
    q_tups = [ts.to_tuple(q, out_names) for q in q_res]
    # All pairs (q1, q2) except trivial ('A', 'A') and ('z', 'z')
    pairs = []
    for q1 in q_tups:
        for q2 in q_tups:
            if (q1, q2) != ('A', 'A') and (q1, q2) != ('z', 'z'):
                pairs.append((q1, q2))
    return sorted(set(pairs), key=str)


def get_catalog(name, n):
    A, z = 'A', 'z'
    if name == 'rfd':
        return [(A, z)]
    if name == 'L0':
        r0 = (2, A, A, z)
        r0s = (n - 1, z, A, A) if n >= 2 else z
        return [(A, r0), (r0, A), (A, r0s), (r0s, A)]
    if name == 'L1':
        r1 = (3, A, A, (3, A, A, z))
        r1s = (n - 2, (n - 2, z, A, A), A, A) if n >= 3 else (2, (2, z, A, A), A, A)
        return [(A, r1), (r1, A), (A, r1s), (r1s, A)]
    if name == 'phi3':
        # Valid in HM_4 (T_5) by HM4_Ladder.hm4_phi3_in_D and its mirror dual
        p3 = (3, A, A, z)
        p3s = (2, z, A, A)
        return [(A, p3), (p3, A), (A, p3s), (p3s, A)]
    if name == 'all_t5':
        r0 = (2, A, A, z); r0s = (3, z, A, A)
        p3 = (3, A, A, z); p3s = (2, z, A, A)
        return [(A, r0), (r0, A), (A, r0s), (r0s, A), (A, p3), (p3, A), (A, p3s), (p3s, A)]
    if name == 'rank0':
        return generate_rank0_catalog(n)
    raise ValueError(f"Unknown catalog: {name} (choose from rfd, L0, L1, phi3, all_t5, rank0)")


def build_contexts(ts, n, uatoms):
    """Depth-1 contexts over {u,v,x,S,O} and depth-2 contexts M_i(alpha, phi(u), psi(v)) / M_i(phi(u), psi(v), alpha)."""
    at = [VI[a] for a in ('u', 'v', 'x', 'S', 'O')]
    seen = set()
    ctx = array('I')

    def add_many(ids):
        for tid in ids:
            if tid not in seen:
                seen.add(tid)
                ctx.append(tid)

    # Depth 1
    aa, bb, cc = array('I'), array('I'), array('I')
    for a, b, c in itertools.product(at, repeat=3):
        aa.append(a); bb.append(b); cc.append(c)
    for op in range(1, n + 1):
        add_many(ts.mk_many(array('B', [op]) * len(aa), aa, bb, cc))

    # Unary depth-1 functions in u (using uatoms)
    ua = [VI[a] for a in uatoms]
    u_id = VI['u']
    ua_a, ua_b, ua_c = array('I'), array('I'), array('I')
    for a, b, c in itertools.product(ua, repeat=3):
        if a == u_id or b == u_id or c == u_id:
            ua_a.append(a); ua_b.append(b); ua_c.append(c)
    u_seen = {u_id}
    unary_u = array('I', [u_id])
    for op in range(1, n + 1):
        for tid in ts.mk_many(array('B', [op]) * len(ua_a), ua_a, ua_b, ua_c):
            if tid not in u_seen:
                u_seen.add(tid)
                unary_u.append(tid)
    mp = ts.identity(); mp[VI['u']] = VI['v']
    unary_v = ts.subst(unary_u, mp)

    # Cartesian product of unary_u x unary_v
    nu, nv = len(unary_u), len(unary_v)
    pu = array('I')
    pv = array('I')
    for u_t in unary_u:
        pu.extend([u_t] * nv)
        pv.extend(unary_v)
    tot = len(pu)
    for op in range(1, n + 1):
        ops = array('B', [op]) * tot
        for al in ('x', 'S', 'O'):
            al_arr = array('I', [VI[al]]) * tot
            add_many(ts.mk_many(ops, al_arr, pu, pv))
            add_many(ts.mk_many(ops, pu, pv, al_arr))
    return ctx


def _group_or(keysA, flagA, keysB):
    """For each row of B: (exists A row with same key, OR of flagA over A rows with same key)."""
    # Map key -> 1 (exists, flag=False) or 2 (exists, flag=True)
    m = {}
    for k, fl in zip(keysA, flagA):
        if fl:
            m[k] = 2
        elif k not in m:
            m[k] = 1
    nb = len(keysB)
    has = bytearray(nb)
    other = bytearray(nb)
    for idx, k in enumerate(keysB):
        v = m.get(k)
        if v:
            has[idx] = 1
            if v == 2:
                other[idx] = 1
    return has, other


def _opt_or(opt_ids, flags, nopt):
    out = bytearray(nopt)
    for o, fl in zip(opt_ids, flags):
        if fl:
            out[o] = 1
    return out


def search(n, catalog_name, uatoms=('u', 'x'), cap_log=23, verbose=True):
    t0 = time.time()
    cat = get_catalog(catalog_name, n)
    ts = TermStore(n, len(VN), cap_log=cap_log)
    ctx = build_contexts(ts, n, uatoms)
    nctx = len(ctx)
    nopt = nctx * len(cat)

    names = {'A': VI['S'], 'z': VI['z']}
    qs = [(ts.intern(q1, names), ts.intern(q2, names)) for q1, q2 in cat]

    m = ts.identity(); m[VI['u']] = VI['z']; m[VI['v']] = VI['z']
    Sf = ts.subst(ctx, m)

    # Row layout: first nopt rows are S-forms (option 0..nopt-1), next nopt rows are E-forms
    opt = array('I', range(nopt))
    opt.extend(range(nopt))
    form = array('I')
    for _ in range(len(cat)):
        form.extend(Sf)
    for a, b in qs:
        m = ts.identity(); m[VI['u']] = a; m[VI['v']] = b
        form.extend(ts.subst(ctx, m))

    def inst(own, par):
        m = ts.identity(); m[VI['S']] = VI[own]; m[VI['O']] = VI[par]
        return ts.subst(form, m)

    K = {k: inst(*v) for k, v in {
        'C': ('p', 'q'), 'W': ('q', 'p'), 'X': ('x', 'x'),
        'Y': ('r', 'r'), 'Y2': ('s', 's'), 'L1': ('x', 'q'), 'L2': ('q', 'x'),
    }.items()}

    if verbose:
        print(f"n={n} catalog={catalog_name} ({len(cat)}) uatoms={list(uatoms)} backend={ts.backend}: "
              f"{nctx} contexts, {nopt} options, {len(opt)} rows, store {ts.size()} ({time.time()-t0:.2f}s)", flush=True)

    X_, Z_ = VI['x'], VI['z']
    omega = _opt_or(opt, (1 if k == Z_ else 0 for k in K['X']), nopt)
    Yx = _opt_or(opt, (1 if k == X_ else 0 for k in K['Y']), nopt)
    rfree = bytearray(1 if a == b else 0 for a, b in zip(K['Y'], K['Y2']))

    om_row = bytearray(omega[o] for o in opt)
    yx_row = bytearray(Yx[o] for o in opt)

    # I-pairs: C(a) == W(b)
    hasA, omA = _group_or(K['W'], om_row, K['C'])
    hasB, omB = _group_or(K['C'], om_row, K['W'])
    inI = bytearray(a | b for a, b in zip(_opt_or(opt, hasA, nopt), _opt_or(opt, hasB, nopt)))
    omPartnerI = bytearray(a | b for a, b in zip(_opt_or(opt, omA, nopt), _opt_or(opt, omB, nopt)))
    _, yxA = _group_or(K['W'], yx_row, K['C'])
    _, yxB = _group_or(K['C'], yx_row, K['W'])
    yxP = bytearray(a | b for a, b in zip(_opt_or(opt, yxA, nopt), _opt_or(opt, yxB, nopt)))
    attachedI = bytearray(inI[i] & (Yx[i] | yxP[i]) for i in range(nopt))
    flagI = bytearray(omega[i] | omPartnerI[i] for i in range(nopt))

    # X-pairs: B1 with C == x, B2 with L2 == L1(B1)
    B1 = _opt_or(opt, (1 if k == X_ else 0 for k in K['C']), nopt)
    l1_a, om_a, opt_a = array('I'), bytearray(), array('I')
    for idx, o in enumerate(opt):
        if B1[o]:
            l1_a.append(K['L1'][idx])
            om_a.append(omega[o])
            opt_a.append(o)
    hasXa, omXa = _group_or(K['L2'], om_row, l1_a)
    hasXb, omXb = _group_or(l1_a, om_a, K['L2'])
    inX = bytearray(a | b for a, b in zip(_opt_or(opt_a, hasXa, nopt), _opt_or(opt, hasXb, nopt)))
    flagX = bytearray(omega[i] | a | b for i, (a, b) in enumerate(zip(_opt_or(opt_a, omXa, nopt), _opt_or(opt, omXb, nopt))))

    if verbose:
        print(f"  I-members={sum(inI)}, attached={sum(attachedI)}, X-members={sum(inX)}, "
              f"Omega={sum(omega)} ({time.time()-t0:.2f}s)", flush=True)

    def keyflags(member, flag, keyname, rowmask=None):
        """Return dict: key -> bool (any contributing row carries Omega flag)."""
        out = {}
        keys = K[keyname]
        for idx, o in enumerate(opt):
            if not member[o]:
                continue
            if rowmask is not None and not rowmask[idx]:
                continue
            k = keys[idx]
            fl = bool(flag[o])
            if fl:
                out[k] = True
            elif k not in out:
                out[k] = False
        return out

    dXP = keyflags(inX, flagX, 'X')
    dIP = keyflags(inI, flagI, 'Y', rfree)
    dCP = keyflags(attachedI, flagI, 'X')
    dDa = keyflags(attachedI, flagI, 'Y', rfree)

    res = {
        'B': sorted(k for k, f in dXP.items() if k in dIP and (f or dIP[k])),
        'C': sorted(k for k, f in dCP.items() if k in dIP and (f or dIP[k])),
        'D': sorted(k for k, f in dIP.items() if k in dDa and (f or dDa[k])),
    }
    if verbose:
        for sh in 'BCD':
            print(f"  shape {sh}: {len(res[sh])} root keys with a complete derivation", flush=True)
            for k in res[sh][:5]:
                print(f"     root key: {ts.show(k, VN)}", flush=True)
        print(f"  done ({time.time()-t0:.2f}s)", flush=True)
    return res


def main():
    ap = argparse.ArgumentParser(description='Linear-memory balanced E-tree lemma search for HM_n^mu')
    ap.add_argument('--calibrate', action='store_true', help='Calibrate on n=3 RFD (expects shape B hits)')
    ap.add_argument('--catalog-gen', type=int, default=None, help='Generate & print rank-0 lemma catalog for order N')
    ap.add_argument('--n', type=int, default=4, help='HM order n')
    ap.add_argument('--catalog', default='L1', help='Lemma catalog: rfd | L0 | L1 | rank0')
    ap.add_argument('--uatoms', default='u,x', help='Comma-separated atoms for unary depth-1 subterms')
    a = ap.parse_args()

    if a.catalog_gen is not None:
        t0 = time.time()
        cat = generate_rank0_catalog(a.catalog_gen)
        print(f"n={a.catalog_gen}: {len(cat)} distinct nontrivial 1-step residual lemmas ({(time.time()-t0)*1000:.1f} ms)")
        for q1, q2 in cat[:20]:
            print(f"  q1={q1}  q2={q2}")
        return

    if a.calibrate:
        res = search(3, 'rfd', uatoms=('u', 'x'), verbose=True)
        ok = len(res['B']) > 0
        print(f"Calibration (n=3, rfd): {'PASS' if ok else 'FAIL'}")
        sys.exit(0 if ok else 1)

    search(a.n, a.catalog, uatoms=tuple(a.uatoms.split(',')), verbose=True)


if __name__ == '__main__':
    main()
