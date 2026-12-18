"""Generic independent check: a k-component Bekic system (bodies given as data) derives the
residual-free diagonal  diag f = mu w. f(diag f, w)  in the mu-e-graph (egraph_fast.py), for chain order n.

System data: list of (slot1, slot2) terms over variables 'a1'..'ak', 'w' in the tuple syntax
(i, x, y, z) = M_i(x, y, z).
The mutual fixpoint is realised by nested mu (Bekic elimination), so every A_j is a closed mu-term."""
import sys, pickle
from egraph_fast import *


def to_db(t, env):
    """tuple term -> de Bruijn term, env maps variable names to terms valid at the current depth."""
    if isinstance(t, str):
        return env[t]
    return M(t[0], to_db(t[1], env), to_db(t[2], env), to_db(t[3], env))


def bekic(system):
    k = len(system)

    def body(j, args):
        # mu w. f(slot1, slot2) with a_1..a_k = args (valid outside the mu)
        env = {('a%d' % (m + 1)): shift(args[m], 1) for m in range(k)}
        env['w'] = b(0)
        s1, s2 = system[j]
        return mu(F(to_db(s1, env), to_db(s2, env)))

    def solve(j, prefix):
        """A_j as a term valid at the current depth, given a_1..a_{j} (0-indexed prefix = a_0..a_{j-1})."""
        pre = [shift(p, 1) for p in prefix] + [b(0)]       # inside the binder for a_j
        rest = []
        for m in range(j + 1, k):
            rest.append(solve(m, pre + rest))
        args = pre + rest
        # A_j = mu a_j. Body_j(args)  -- Body_j itself is mu w. f(...), and a_j = mu a_j. Body_j
        # The Bekic equation is a_j = Body_j(a_1..a_k); Body_j is the mu w.-term.
        return mu(body(j, args))

    # top level: A_1 closed, then A_2.. by substitution
    A = [solve(0, [])]
    for j in range(1, k):
        A.append(solve(j, A[:]))
    return A


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    if len(sys.argv) > 2:
        system = pickle.load(open(sys.argv[2], 'rb'))
    else:
        # Gemini's order-3 system (calibration)
        system = [
            ((1, 'w', 'a1', 'a2'), (1, 'w', 'a1', (2, 'a2', 'a3', 'a3'))),
            ((2, 'a1', 'a2', 'a2'), (2, 'a1', (1, 'a2', 'w', 'a3'), (2, 'w', 'a3', 'a3'))),
            ('a1', (2, 'a1', (1, 'a1', 'w', 'a3'), (2, 'w', 'a3', 'a4'))),
            ('a1', (3, 'a1', (3, 'a3', 'a4', 'a4'), (3, 'a3', 'a4', 'w'))),
        ]
    A = bekic(system)
    for nn in sorted({n, n + 1}):
        eg = EGraph(n=nn, max_gen=9, max_nodes=2_000_000)
        ids = [eg.insert(t) for t in A]
        D = diag_of(lambda u, v: F(u, v))
        d = eg.insert(D)
        r = eg.insert(mu(F(shift(D, 1), b(0))))
        res = eg.saturate(max_rounds=60, stop=lambda g: g.eq(d, r))
        merged = [eg.eq(ids[0], i) for i in ids]
        print(f"n={nn}: RFD derived: {eg.eq(d, r)}   A1==Aj: {merged}   [{len(eg.hc)} nodes] {res}", flush=True)
