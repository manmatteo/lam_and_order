"""
Claim: for every n >= 1 there is a nontrivial algebra satisfying the order-n HM chain
  M1 x y y = x,  Mi x x y = M(i+1) x y y (i<n),  Mn x x y = y
in which EVERY unary polynomial has a fixpoint (non-uniformly; no mu-congruence).

Construction (free, stage by stage): for a polynomial t(z, params), normalize t with the
terminating (LPO, M1>...>Mn) and confluent TRS
  M1 x y y -> x,  Mi x x y -> M(i+1) x y y,  Mn x x y -> y
after evaluating z-free subterms to elements.  If the normal form is an element d, d is a
fixpoint (t is constant); if it is z, anything is.  Otherwise evaluate at a FRESH c: every
z-containing normal subterm hits an undefined table entry (it mentions c) and gets a fresh
value, except the root, which is set to c.  Only repeat-triples are constrained by the
identities, and the normal form has none at z-positions, so nothing conflicts.

This script runs the construction on many random and adversarial polynomials, completes the
table on the resulting finite set with defaults, and then checks independently that
(a) all chain identities hold on the whole finite algebra, and
(b) every processed polynomial really satisfies t(fix) = fix in the completed algebra.
"""
import random, itertools, sys

class Alg:
    def __init__(self, n, base=2):
        self.n, self.tab, self.size = n, {}, base
    def fresh(self):
        self.size += 1; return self.size - 1
    def canon(self, i, x, y, z):
        """Return ('val', v) if forced by identities, else ('key', k) for the table slot."""
        n = self.n
        if i == 1 and y == z: return ('val', x)
        if x == y:
            if i == n: return ('val', z)
            return self.canon(i + 1, x, z, z)
        return ('key', (i, x, y, z))
    def app(self, i, x, y, z, define=True, forced_value=None):
        kind, v = self.canon(i, x, y, z)
        if kind == 'val': return v
        if v not in self.tab:
            if not define: raise KeyError(v)
            self.tab[v] = self.fresh() if forced_value is None else forced_value
        return self.tab[v]

def has_z(t): return t == 'z' or (isinstance(t, tuple) and any(has_z(s) for s in t[1:]))

def norm(A, t):
    """Evaluate z-free parts to elements; normalize z-parts with the HM TRS."""
    if t == 'z' or isinstance(t, int): return t
    i, a, b, c = t[0], norm(A, t[1]), norm(A, t[2]), norm(A, t[3])
    if not any(has_z(s) for s in (a, b, c)):
        return A.app(i, a, b, c)
    if i == 1 and b == c: return a
    if a == b:
        if i == A.n: return c
        return norm(A, (i + 1, a, c, c))
    return (i, a, b, c)

def eval_at(A, t, zval, root_value=None, top=True):
    if t == 'z': return zval
    if isinstance(t, int): return t
    i = t[0]
    args = [eval_at(A, s, zval, top=False) for s in t[1:]]
    kind, k = A.canon(i, *args)
    if kind == 'val':
        assert not (top and root_value is not None), "root of a normal form must be free"
        return k
    if top and root_value is not None:
        assert k not in A.tab, "root slot unexpectedly defined"
        A.tab[k] = root_value; return root_value
    if k not in A.tab:
        assert has_z(t), "z-free subterm should have been evaluated in norm()"
        A.tab[k] = A.fresh()
    return A.tab[k]

def make_fixpoint(A, t):
    nf = norm(A, t)
    if isinstance(nf, int): return nf
    if nf == 'z': return 0
    c = A.fresh()
    v = eval_at(A, nf, c, root_value=c)
    assert v == c
    return c

def rand_term(A, depth, rng):
    if depth == 0 or rng.random() < 0.25:
        r = rng.random()
        if r < 0.4: return 'z'
        return rng.randrange(A.size)
    return (rng.randint(1, A.n),) + tuple(rand_term(A, depth - 1, rng) for _ in range(3))

def full_eval(A, t, zval):
    if t == 'z': return zval
    if isinstance(t, int): return t
    return A.app(t[0], *(full_eval(A, s, zval) for s in t[1:]), define=False)

def run(n, rounds, seed):
    rng = random.Random(seed)
    A = Alg(n)                      # elements 0 ('a') and 1 ('b'), distinct
    processed = []
    # adversarial polynomials first: translations, discriminator shapes, nested mixes
    adv = []
    for i in range(1, n + 1):
        adv += [(i, 'z', 0, 1), (i, 0, 'z', 1), (i, 0, 1, 'z'), (i, 1, 'z', 0), (i, 'z', 1, 0)]
        adv += [(i, (i, 0, 'z', 1), 'z', 0), (i, 0, (i, 'z', 0, 1), 1)]
    for t in adv:
        processed.append((t, make_fixpoint(A, t)))
    for _ in range(rounds):
        t = rand_term(A, rng.randint(1, 4), rng)
        processed.append((t, make_fixpoint(A, t)))
    # total completion with defaults (undefined free slots := first argument), never stored
    N = A.size
    def M(i, x, y, z):
        kind, k = A.canon(i, x, y, z)
        if kind == 'val': return k
        return A.tab.get(k, x)
    for x in range(N):
        for y in range(N):
            assert M(1, x, y, y) == x
            assert M(n, x, x, y) == y
            for i in range(1, n):
                assert M(i, x, x, y) == M(i + 1, x, y, y)
    def full_eval(t, zval):
        if t == 'z': return zval
        if isinstance(t, int): return t
        return M(t[0], *(full_eval(s, zval) for s in t[1:]))
    # (b) every processed polynomial has its claimed fixpoint
    bad = [(t, f) for (t, f) in processed if full_eval(t, f) != f]
    return N, len(processed), bad

for n in (1, 2, 3, 4):
    for seed in range(5):
        N, k, bad = run(n, rounds=400, seed=seed)
        assert not bad, bad[:3]
    print(f"n={n}: OK  (last run: {N} elements, {k} polynomials, all with fixpoints; identities hold)")
