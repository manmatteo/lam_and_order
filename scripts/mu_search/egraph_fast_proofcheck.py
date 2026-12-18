"""Independent checker for equational proofs written by egraph_fast_explain.py.

Shares no code with mu_egraph / egraph_fast.  Reads the JSON proof, converts every term to its own
hash-consed de Bruijn representation, and checks each equation, in order, from its premises (which
must come earlier):
    refl, sym, trans, cong (same head; for mu z_k. s = mu z_k. t the premise is s = t with z_k free --
    sound because every proved equation holds for all values of its free variables),
    ax   (an instance of an HM_n chain equation, either direction):
           M1 x y y = x,   Mi x x y = M(i+1) x y y (1 <= i < n),   Mn x x y = y,
    fold (mu z. t = t[mu z. t / z]),
    lemma SCHEME MASK: T = mu z. body[A or r_A(z) per occurrence of z], A := T, r from the scheme table
         below.  The lemma schemes are ASSUMED valid in HM_n (see search_n4_lemmas.py); the checker
         only verifies that each step is a correct instance and reports which schemes were used.
Finally checks that the goal equation is between the claimed terms.

usage: python egraph_fast_proofcheck.py proof.json [--lhs x --rhs omega]
"""
import json, sys
from collections import Counter

sys.setrecursionlimit(1000000)

# ---------------------------------------------------------------- hash-consed de Bruijn terms
# ('P', name) | ('Z', k) free eigenvariable | ('B', i) | ('M', i, a, b, c) | ('F', a, b) | ('MU', body)
TAB, IDX, LOOSE = [], {}, []


def H(t):
    i = IDX.get(t)
    if i is None:
        i = IDX[t] = len(TAB)
        TAB.append(t)
        tag = t[0]
        if tag == 'B':
            lo = t[1] + 1
        elif tag == 'M':
            lo = max(LOOSE[t[2]], LOOSE[t[3]], LOOSE[t[4]])
        elif tag == 'F':
            lo = max(LOOSE[t[1]], LOOSE[t[2]])
        elif tag == 'MU':
            lo = max(LOOSE[t[1]] - 1, 0)
        else:
            lo = 0
        LOOSE.append(lo)
    return i


_shm = {}


def shift(t, d, c=0):
    if LOOSE[t] <= c:
        return t
    k = (t, d, c)
    r = _shm.get(k)
    if r is None:
        u = TAB[t]
        if u[0] == 'B':
            r = H(('B', u[1] + d))
        elif u[0] == 'M':
            r = H(('M', u[1], shift(u[2], d, c), shift(u[3], d, c), shift(u[4], d, c)))
        elif u[0] == 'F':
            r = H(('F', shift(u[1], d, c), shift(u[2], d, c)))
        else:
            r = H(('MU', shift(u[1], d, c + 1)))
        _shm[k] = r
    return r


_inm = {}


def instantiate(t, s, j=0):
    """t with index j := shift(s, j), larger loose indices decremented"""
    if LOOSE[t] <= j:
        return t
    k = (t, s, j)
    r = _inm.get(k)
    if r is None:
        u = TAB[t]
        if u[0] == 'B':
            r = shift(s, j) if u[1] == j else H(('B', u[1] - 1))
        elif u[0] == 'M':
            r = H(('M', u[1], instantiate(u[2], s, j), instantiate(u[3], s, j), instantiate(u[4], s, j)))
        elif u[0] == 'F':
            r = H(('F', instantiate(u[1], s, j), instantiate(u[2], s, j)))
        else:
            r = H(('MU', instantiate(u[1], s, j + 1)))
        _inm[k] = r
    return r


def unfold(t):
    u = TAB[t]
    assert u[0] == 'MU'
    return instantiate(u[1], t)


# lemma schemes: r(A, z) as functions on hash-consed terms
SCHEMES = {
    'L0': lambda A, z: H(('M', 2, A, A, z)),
    'L0s': lambda A, z: H(('M', 3, z, A, A)),
    'L1': lambda A, z: H(('M', 3, A, A, H(('M', 3, A, A, z)))),
    'L1s': lambda A, z: H(('M', 2, H(('M', 2, z, A, A)), A, A)),
    'RD': lambda A, z: H(('M', 2, A, A, z)),
    'RD*': lambda A, z: H(('M', 2, z, A, A)),
}


def lemma_instance(T, scheme, mask):
    body = TAB[T][1]
    r = SCHEMES[scheme]
    ctr = [0]

    def go(t, d):
        u = TAB[t]
        tag = u[0]
        if tag == 'B':
            if u[1] != d:
                return t
            j = ctr[0]
            ctr[0] += 1
            A = shift(T, d + 1)
            return r(A, H(('B', d))) if mask >> j & 1 else A
        if tag == 'M':
            return H(('M', u[1], go(u[2], d), go(u[3], d), go(u[4], d)))
        if tag == 'F':
            return H(('F', go(u[1], d), go(u[2], d)))
        if tag == 'MU':
            return H(('MU', go(u[1], d + 1)))
        return t
    out = H(('MU', go(body, 0)))
    return out, ctr[0]


# ---------------------------------------------------------------- checking
def check(path, want_lhs=None, want_rhs=None, verbose=True):
    P = json.load(open(path))
    n = P['n']
    terms = P['terms']
    dbm = {}

    def db(i, binders=()):
        k = (i, binders)
        r = dbm.get(k)
        if r is None:
            t = terms[i]
            tag = t[0]
            if tag == 'p':
                r = H(('P', t[1]))
            elif tag == 'z':
                r = H(('B', binders.index(t[1]))) if t[1] in binders else H(('Z', t[1]))
            elif tag == 'M':
                r = H(('M', t[1], db(t[2], binders), db(t[3], binders), db(t[4], binders)))
            elif tag == 'f':
                r = H(('F', db(t[2 - 1], binders), db(t[2], binders)))
            elif tag == 'mu':
                r = H(('MU', db(t[2], (t[1],) + binders)))
            else:
                raise ValueError(t)
            dbm[k] = r
        return r

    E = []          # proved equations as (lhs db, rhs db)
    rules = Counter()
    lemmas = Counter()
    axioms = Counter()
    for idx, e in enumerate(P['eqs']):
        L, R = db(e['lhs']), db(e['rhs'])
        rule = e['rule']
        prem = e['prem']
        assert all(p < idx for p in prem), f'eq {idx}: premise not earlier'
        ok = False
        if rule == 'refl':
            ok = L == R
        elif rule == 'sym':
            a = E[prem[0]]
            ok = (a[1], a[0]) == (L, R)
        elif rule == 'trans':
            a, b = E[prem[0]], E[prem[1]]
            ok = a[0] == L and a[1] == b[0] and b[1] == R
        elif rule == 'cong':
            tl, tr = terms[e['lhs']], terms[e['rhs']]
            if tl[0] != tr[0]:
                ok = False
            elif tl[0] == 'M':
                ok = tl[1] == tr[1] and len(prem) == 3 and all(
                    E[p] == (db(tl[2 + j]), db(tr[2 + j])) for j, p in enumerate(prem))
            elif tl[0] == 'f':
                ok = len(prem) == 2 and all(E[p] == (db(tl[1 + j]), db(tr[1 + j])) for j, p in enumerate(prem))
            elif tl[0] == 'mu':
                # mu z_k. s = mu z_k. t  from  s = t  (z_k free in the premise)
                ok = tl[1] == tr[1] and len(prem) == 1 and E[prem[0]] == (db(tl[2]), db(tr[2]))
            else:
                ok = L == R
        elif rule == 'ax':
            ok = is_axiom(L, R, n) or is_axiom(R, L, n)
            axioms[e.get('name')] += 1
        elif rule == 'fold':
            ok = TAB[L][0] == 'MU' and unfold(L) == R
        elif rule == 'lemma':
            ok = TAB[L][0] == 'MU' and lemma_instance(L, e['scheme'], e['mask'])[0] == R
            lemmas[e['scheme']] += 1
        if not ok:
            raise AssertionError(f'equation {idx} ({rule}) does not check: {e}')
        rules[rule] += 1
        E.append((L, R))
    g = E[P['goal']]
    if want_lhs is not None:
        assert g == (want_lhs, want_rhs) or g == (want_rhs, want_lhs), 'goal is not the claimed equation'
    if verbose:
        print(f"checked {len(E)} equations OK ({dict(rules)}); n = {n}")
        print(f"  chain-axiom instances: {dict(axioms)}")
        print(f"  lemma-scheme instances (ASSUMED valid): {dict(lemmas) or 'none'}")
        print(f"  goal: {show(g[0])}  =  {show(g[1])}")
    return E, g, lemmas


def is_axiom(L, R, n):
    t = TAB[L]
    if t[0] != 'M':
        return False
    i, a, b, c = t[1], t[2], t[3], t[4]
    if i == 1 and b == c and R == a:
        return True
    if i == n and a == b and R == c:
        return True
    if i < n and a == b and R == H(('M', i + 1, a, c, c)):
        return True
    return False


def show(t, names='zyxwvu', depth=0):
    u = TAB[t]
    tag = u[0]
    if tag == 'P':
        return u[1]
    if tag == 'Z':
        return f'zeta{u[1]}'
    if tag == 'B':
        return names[(depth - 1 - u[1]) % len(names)] if u[1] < depth else f'#{u[1]}'
    if tag == 'M':
        return f"M{u[1]}({show(u[2], names, depth)},{show(u[3], names, depth)},{show(u[4], names, depth)})"
    if tag == 'F':
        return f"f({show(u[1], names, depth)},{show(u[2], names, depth)})"
    return f"mu {names[depth % len(names)]}. {show(u[1], names, depth + 1)}"


if __name__ == '__main__':
    path = sys.argv[1]
    x = H(('P', 'x'))
    om = H(('MU', H(('B', 0))))
    check(path, x, om)
    print('goal is x = mu z. z: OK')
