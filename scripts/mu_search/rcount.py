"""
Two-valued R-path count for hybrid (unfold + mu-ext) Bekic systems.

Setting (generic f, pure chain bodies):
  A_c = mu w. f(T_c^1(a_1..a_k, w), T_c^2(a_1..a_k, w)),   c = 1..k
Links, each with a validity partition pi (the merges available when it was derived):
  U(p,q):  T_p(x; x_p) = T_q(x; x_q)   for all x constant on the blocks of pi
  E(p,q):  T_p(x; w)   = T_q(x; w)     for all x constant on the blocks of pi, all w
Endpoints (residual-free diagonal):  T_1(a..a; u) = (u, u),   T_k(a..a; z) = (a, z).

If s R t (R reflexive, compatible) then evaluating at points in {s,t}^{k+1} gives a walk
  t = e_0 R e_1 R ... R e_m = s
(equalities = links/endpoints at a fixed point, R-steps = raise coordinates s -> t).
So the system forces R^{-1} <= R^m in every HM_n algebra. HM_n has algebras that are not
n-permutable, i.e. with R^{-1} not <= R^{n-1}, hence:   m <= n-1  ==>  system impossible for order n.
We compute the least such m for slot 1 and slot 2 (0-1 BFS with bitsets).
"""
import itertools, sys

INF = 10**9


def rcount(k, links, slot, maxd=12):
    """links: list of (typ, p, q, blocks) with p, q in 0..k-1, blocks = list of lists (validity partition)."""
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
        # all x in {0,1}^k constant on blocks
        for vals in itertools.product((0, 1), repeat=len(blocks)):
            x = 0
            for bl, v in zip(blocks, vals):
                if v:
                    for j in bl:
                        x |= 1 << j
            if typ == 'U':
                xp, xq = (x >> p) & 1, (x >> q) & 1
                union(p * P + (x | (xp << k)), q * P + (x | (xq << k)))
            else:
                for w in (0, 1):
                    union(p * P + (x | (w << k)), q * P + (x | (w << k)))

    classes = {}
    for i in range(N):
        classes.setdefault(find(i), []).append(i)
    cmasks = []
    for mem in classes.values():
        if len(mem) > 1:
            m = 0
            for i in mem:
                m |= 1 << i
            cmasks.append(m)

    def close(S):
        changed = True
        while changed:
            changed = False
            for m in cmasks:
                if S & m and (S & m) != m:
                    S |= m
                    changed = True
        return S

    # tiled masks of positions with bit j == 0
    tiles = []
    for j in range(k + 1):
        m = 0
        for c in range(k):
            for code in range(P):
                if not (code >> j) & 1:
                    m |= 1 << (c * P + code)
        tiles.append(m)

    def up(S):
        for j in range(k + 1):
            S |= (S & tiles[j]) << (1 << j)
        return S

    allone = (1 << k) - 1
    st = lambda c, x, w: 1 << (c * P + (x | (w << k)))
    first, last = 0, k - 1
    S0 = T = 0
    for a in (0, allone):
        S0 |= st(first, a, 1)
        T |= st(first, a, 0)
    if slot == 2:
        for a in (0, allone):
            S0 |= st(last, a, 1)
            T |= st(last, a, 0)
    else:
        for w in (0, 1):
            S0 |= st(last, allone, w)
            T |= st(last, 0, w)
    D = close(S0)
    for d in range(maxd + 1):
        if D & T:
            return d
        D2 = close(up(D))
        if D2 == D:
            return INF
        D = D2
    return INF


def sequential(k, seq):
    """seq: list of (typ, p, q); validity of each link = partition just before it."""
    uf = list(range(k))

    def f(a):
        while uf[a] != a:
            a = uf[a]
        return a
    links = []
    for typ, p, q in seq:
        blocks = {}
        for j in range(k):
            blocks.setdefault(f(j), []).append(j)
        links.append((typ, p, q, list(blocks.values())))
        uf[f(p)] = f(q)
    return links


def with_rounds(k, rounds):
    """rounds: list of lists of (typ, p, q); all links in a round use the partition after previous rounds."""
    uf = list(range(k))

    def f(a):
        while uf[a] != a:
            a = uf[a]
        return a
    links = []
    for rnd in rounds:
        blocks = {}
        for j in range(k):
            blocks.setdefault(f(j), []).append(j)
        bl = list(blocks.values())
        for typ, p, q in rnd:
            links.append((typ, p, q, bl))
        for typ, p, q in rnd:
            uf[f(p)] = f(q)
    return links


def counts(k, links):
    return rcount(k, links, 1), rcount(k, links, 2)


def merge_sequences(k):
    """All sequential merge sequences (spanning trees with ordered edges and types)."""
    def rec(blocks, seq):
        if len(blocks) == 1:
            yield list(seq)
            return
        for i in range(len(blocks)):
            for j in range(i + 1, len(blocks)):
                rest = [b for t, b in enumerate(blocks) if t not in (i, j)]
                nb = rest + [blocks[i] + blocks[j]]
                for p in blocks[i]:
                    for q in blocks[j]:
                        for typ in 'UE':
                            seq.append((typ, p, q))
                            yield from rec(nb, seq)
                            seq.pop()
    yield from rec([[j] for j in range(k)], [])


if __name__ == '__main__':
    # Calibration
    print("all-unfold chain k=4      :", counts(4, sequential(4, [('U', 0, 1), ('U', 1, 2), ('U', 2, 3)])))
    n3 = with_rounds(4, [[('U', 0, 1), ('U', 2, 3)], [('E', 1, 2)]])
    print("Inconsistency_N3 topology  :", counts(4, n3), " (must be >= 3 in both slots: the n=3 proof exists)")
    print("sequential u-e-u k=4       :", counts(4, sequential(4, [('U', 0, 1), ('E', 1, 2), ('U', 2, 3)])))
    par6 = with_rounds(6, [[('U', 0, 1), ('U', 2, 3), ('U', 4, 5)], [('E', 1, 2), ('E', 3, 4)]])
    print("Gemini 'parallel' k=6      :", counts(6, par6))
    gem6 = with_rounds(6, [[('U', 0, 1), ('U', 4, 5)], [('U', 2, 3)], [('E', 1, 2), ('E', 3, 4)]])
    print("parallel k=6, U34 after U12,U56:", counts(6, gem6))

    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    for k in range(2, kmax + 1):
        best = {}
        tot = 0
        for seq in merge_sequences(k):
            tot += 1
            m = min(counts(k, sequential(k, seq)))
            if m not in best:
                best[m] = seq
        print(f"k={k}: {tot} sequential systems; achievable min-slot counts: {sorted(best)}")
        for m in sorted(best):
            if m >= 3:
                print(f"   m={m} example: {best[m]}")
