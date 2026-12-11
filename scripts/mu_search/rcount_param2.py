"""Parameter systems done right: the parameter x is component k-1 with body T_{k-1}(a; w) = a_{k-1}
(its own coordinate, at EVERY point); the Omega end is T_0(a..a; w) = w.  Links may connect into the
parameter component (that is how Plotkin-Simpson merge A with x).  Exact 2-valued forced count."""
import itertools, sys, time
from multiprocessing import Pool
from rcount_paths import path_links
from rcount_strahler import rank

INF = 10**9


def count(k, links, maxd=12):
    P = 1 << (k + 1)
    N = k * P
    parent = list(range(N))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a, b):
        a, b = find(a), find(b)
        if a != b:
            parent[a] = b
    for typ, p, q, blocks in links:
        for vals in itertools.product((0, 1), repeat=len(blocks)):
            x = 0
            for bl, v in zip(blocks, vals):
                if v:
                    for j in bl:
                        x |= 1 << j
            if typ == 'U':
                union(p * P + (x | (((x >> p) & 1) << k)), q * P + (x | (((x >> q) & 1) << k)))
            else:
                for w in (0, 1):
                    union(p * P + (x | (w << k)), q * P + (x | (w << k)))
    classes = {}
    for i in range(N):
        classes.setdefault(find(i), []).append(i)
    cmasks = [sum(1 << i for i in mem) for mem in classes.values() if len(mem) > 1]

    def close(S):
        changed = True
        while changed:
            changed = False
            for m in cmasks:
                if S & m and (S & m) != m:
                    S |= m
                    changed = True
        return S
    tiles = []
    for j in range(k + 1):
        tiles.append(sum(1 << (c * P + code) for c in range(k) for code in range(P) if not (code >> j) & 1))

    def up(S):
        for j in range(k + 1):
            S |= (S & tiles[j]) << (1 << j)
        return S
    allone = (1 << k) - 1
    S0 = T = 0
    last = k - 1
    for code in range(P):                       # parameter component: value = its own coordinate
        if (code >> last) & 1:
            S0 |= 1 << (last * P + code)
        else:
            T |= 1 << (last * P + code)
    for a in (0, allone):                       # Omega end
        S0 |= 1 << (0 * P + (a | (1 << k)))
        T |= 1 << (0 * P + (a | (0 << k)))
    D = close(S0)
    if D & T:
        return 0
    for d in range(1, maxd + 1):
        D2 = close(up(D))
        if D2 & T:
            return d
        if D2 == D:
            return INF
        D = D2
    return INF


def work(args):
    k, types = args
    hist, best = {}, None
    for order in itertools.permutations(range(k - 1)):
        c = count(k, path_links(k, types, order))
        hist[c] = hist.get(c, 0) + 1
        if best is None or (c != INF and c > best[0]):
            best = (c, types, order)
    return hist, best


if __name__ == '__main__':
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for k in range(2, kmax + 1):
        t0 = time.time()
        hist, best = {}, None
        with Pool(10) as pool:
            for h, b in pool.imap_unordered(work, [(k, ''.join(t)) for t in itertools.product('UE', repeat=k - 1)]):
                for c, v in h.items():
                    hist[c] = hist.get(c, 0) + v
                if b and (best is None or b[0] > best[0]):
                    best = b
        hs = {('inf' if a == INF else a): b for a, b in sorted(hist.items())}
        print(f"k={k} (incl. parameter component): histogram {hs}; max finite {best[0]} at {best[1]} {best[2]} ({time.time()-t0:.1f}s)", flush=True)
