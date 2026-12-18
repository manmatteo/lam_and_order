"""
Full-model constraint propagation for hybrid Bekic systems (sound obstruction, all term depths).

Unknowns: slot-2 bodies T_c : A^(k+1) -> A, c = 1..k, as value-set arrays over the WHOLE finite model A.
Constraints (all necessary for genuine HM_n term functions):
  - link identities at every point of A^k satisfying the link's validity partition,
  - endpoints T_1(a..a; u) = u = T_k(a..a; u),
  - preservation of every reflexive compatible binary relation rho = Sg(Delta + (a,b)) of A
    (arc consistency for x rho x' coordinatewise, computed exactly axis by axis).
An empty value set proves the topology impossible in A, hence impossible in HM_n.
"""
import itertools, sys, time
import numpy as np
from pinned_subalg import load_model
from rcount import with_rounds
from rcount_paths import path_links


def relations(model, n):
    size, M, R, s, t = model
    rels = []
    diag = {(a, a) for a in range(size)}
    for a, b in itertools.product(range(size), repeat=2):
        if a == b:
            continue
        S = set(diag) | {(a, b)}
        frontier = list(S)
        while frontier:
            new = []
            L = list(S)
            for i in range(1, n + 1):
                op = M[i]
                for x in L:
                    for y in L:
                        for z in L:
                            v = (op[x[0]][y[0]][z[0]], op[x[1]][y[1]][z[1]])
                            if v not in S:
                                S.add(v); new.append(v)
            frontier = new
        if len(S) < size * size:
            fs = frozenset(S)
            if fs not in rels:
                rels.append(fs)
    return rels


def run(k, links, model, n, verbose=True, maxit=200):
    size = model[0]
    shape = (size,) * (k + 1)                     # axes: a1..ak, w
    D = np.full((k,) + shape, (1 << size) - 1, dtype=np.uint8)
    # endpoints
    for a in range(size):
        for u in range(size):
            idx = (a,) * k + (u,)
            D[(0,) + idx] &= 1 << u
            D[(k - 1,) + idx] &= 1 << u
    # link index arrays
    L = []
    for typ, p, q, blocks in links:
        ip, iq = [], []
        for vals in itertools.product(range(size), repeat=len(blocks)):
            x = [0] * k
            for bl, v in zip(blocks, vals):
                for j in bl:
                    x[j] = v
            if typ == 'U':
                ip.append(tuple(x) + (x[p],)); iq.append(tuple(x) + (x[q],))
            else:
                for wv in range(size):
                    ip.append(tuple(x) + (wv,)); iq.append(tuple(x) + (wv,))
        ip = np.ravel_multi_index(np.array(ip).T, shape)
        iq = np.ravel_multi_index(np.array(iq).T, shape)
        L.append((p, q, ip, iq))
    rels = relations(model, n)
    tables = []
    for rho in rels:
        img = np.zeros(1 << size, dtype=np.uint8)
        pre = np.zeros(1 << size, dtype=np.uint8)
        for m in range(1 << size):
            for a, b in rho:
                if (m >> a) & 1:
                    img[m] |= 1 << b
                if (m >> b) & 1:
                    pre[m] |= 1 << a
        tables.append((rho, img, pre))
    if verbose:
        print(f"  {len(rels)} reflexive compatible relations used", flush=True)
    flat = D.reshape(k, -1)
    for it in range(maxit):
        before = D.copy()
        for p, q, ip, iq in L:
            m = flat[p, ip] & flat[q, iq]
            flat[p, ip] = m
            flat[q, iq] = m
        for c in range(k):
            for rho, img, pre in tables:
                # forward: D(x') <= AND_{x rho x'} img(D(x))
                G = img[D[c]]
                for ax in range(k + 1):
                    G2 = np.full_like(G, (1 << size) - 1)
                    for a, b in rho:
                        sl_b = [slice(None)] * (k + 1); sl_b[ax] = b
                        sl_a = [slice(None)] * (k + 1); sl_a[ax] = a
                        G2[tuple(sl_b)] &= G[tuple(sl_a)]
                    G = G2
                D[c] &= G
                H = pre[D[c]]
                for ax in range(k + 1):
                    H2 = np.full_like(H, (1 << size) - 1)
                    for a, b in rho:
                        sl_b = [slice(None)] * (k + 1); sl_b[ax] = b
                        sl_a = [slice(None)] * (k + 1); sl_a[ax] = a
                        H2[tuple(sl_a)] &= H[tuple(sl_b)]
                    H = H2
                D[c] &= H
        empty = int((D == 0).sum())
        if verbose:
            sizes = np.unpackbits(D[..., None], axis=-1).sum(-1)
            print(f"  sweep {it}: empty cells {empty}, mean domain size {sizes.mean():.3f}", flush=True)
        if empty:
            return False, D
        if np.array_equal(before, D):
            return True, D
    return True, D


if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if which in ('cal', 'all'):
        m3 = load_model('hm3_model_opus.txt', n=3)
        print("[n=3] Gemini N3 topology (must stay consistent):")
        ok, _ = run(4, path_links(4, 'UEU', (0, 2, 1)), m3, 3)
        print("   ->", "consistent (no obstruction)" if ok else "CONTRADICTION")
        print("[n=3] sequential u-e-u, U34 last (count 2, must die):")
        ok, _ = run(4, path_links(4, 'UEU', (0, 1, 2)), m3, 3)
        print("   ->", "consistent (no obstruction)" if ok else "CONTRADICTION")
    if which in ('k8', 'all'):
        m4 = load_model('hm4_model_opus.txt', n=4)
        for name, order in [('balanced k=8, sym order', (0, 4, 2, 6, 3, 5, 1)), ('balanced k=8, order U12,U34,U56,U78', (0, 4, 1, 6, 2, 5, 3))]:
            print(f"[n=4] {name}:")
            t0 = time.time()
            ok, _ = run(8, path_links(8, 'UEUEUEU', order), m4, 4)
            print("   ->", "consistent (no obstruction)" if ok else "CONTRADICTION: topology impossible at all depths", f"({time.time()-t0:.0f}s)")


# ---------------- reusable pieces (step 1: per-chain propagation) ----------------
def link_arrays(k, links, size, only=None):
    shape = (size,) * (k + 1)
    L = []
    for li, (typ, p, q, blocks) in enumerate(links):
        if only is not None and li not in only:
            continue
        ip, iq = [], []
        for vals in itertools.product(range(size), repeat=len(blocks)):
            x = [0] * k
            for bl, v in zip(blocks, vals):
                for j in bl:
                    x[j] = v
            if typ == 'U':
                ip.append(tuple(x) + (x[p],)); iq.append(tuple(x) + (x[q],))
            else:
                for wv in range(size):
                    ip.append(tuple(x) + (wv,)); iq.append(tuple(x) + (wv,))
        L.append((p, q, np.ravel_multi_index(np.array(ip).T, shape), np.ravel_multi_index(np.array(iq).T, shape)))
    return L


def rel_tables(model, n):
    size = model[0]
    tables = []
    for rho in relations(model, n):
        img = np.zeros(1 << size, dtype=np.uint8)
        pre = np.zeros(1 << size, dtype=np.uint8)
        for m in range(1 << size):
            for a, b in rho:
                if (m >> a) & 1:
                    img[m] |= 1 << b
                if (m >> b) & 1:
                    pre[m] |= 1 << a
        tables.append((tuple(rho), img, pre))
    return tables


def propagate(D, k, size, L, tables, comps, maxit=60):
    """In-place propagation on components `comps` only (others treated as fixed)."""
    full = (1 << size) - 1
    flat = D.reshape(k, -1)
    for it in range(maxit):
        before = D[list(comps)].copy()
        for p, q, ip, iq in L:
            m = flat[p, ip] & flat[q, iq]
            flat[p, ip] = m
            flat[q, iq] = m
        for c in comps:
            for rho, img, pre in tables:
                G = img[D[c]]
                for ax in range(k + 1):
                    G2 = np.full_like(G, full)
                    for a, b in rho:
                        sl_b = [slice(None)] * (k + 1); sl_b[ax] = b
                        sl_a = [slice(None)] * (k + 1); sl_a[ax] = a
                        G2[tuple(sl_b)] &= G[tuple(sl_a)]
                    G = G2
                D[c] &= G
                H = pre[D[c]]
                for ax in range(k + 1):
                    H2 = np.full_like(H, full)
                    for a, b in rho:
                        sl_b = [slice(None)] * (k + 1); sl_b[ax] = b
                        sl_a = [slice(None)] * (k + 1); sl_a[ax] = a
                        H2[tuple(sl_a)] &= H[tuple(sl_b)]
                    H = H2
                D[c] &= H
            if not D[c].all():
                return False, it
        if np.array_equal(before, D[list(comps)]):
            return True, it
    return True, maxit
