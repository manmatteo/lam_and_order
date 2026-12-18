"""Proof extraction for egraph_fast (explain=True).

Every union of the e-graph is recorded in a proof forest between two witness term nodes, with its
reason (chain-rule instance, fold of a closure, lemma-scheme instance, or congruence).  explain(a, b)
turns the forest path between two term nodes into a list of equations between explicit terms, each
justified by one of:
    refl | sym p | trans p q | cong p1..pk (same head, equal arguments; for mu: equal bodies opened at
    the binder's eigenvariable) | ax NAME (an instance of an HM_n chain equation) | fold (mu z.t = t[mu z.t/z])
    | lemma SCHEME MASK (an instance of a residual-lemma scheme, see search_n4_lemmas.RES)
Terms are written with named eigenvariables:  ['p', name] | ['z', k] | ['M', i, a, b, c] | ['f', a, b]
| ['mu', k, body] (binds z_k in body), a, b, c, body being indices into the term table.

The output (JSON) is checked by egraph_fast_proofcheck.py, which shares no code with the engines.
"""
import json, sys
import egraph_fast as E

sys.setrecursionlimit(1000000)


class Explainer:
    def __init__(self, eg):
        assert eg.explain, 'the e-graph must be built with explain=True'
        self.eg = eg
        self.terms = []           # output term table
        self.tidx = {}            # structural tuple -> index
        self.of_id = {}           # e-graph id -> term index
        self.eqs = []             # output equations
        self.proved = {}          # (a, b) -> eq index
        self.eqidx = {}           # (lhs, rhs, rule-sig) dedup

    # ------------------------------------------------ terms
    def T(self, tup):
        i = self.tidx.get(tup)
        if i is None:
            i = self.tidx[tup] = len(self.terms)
            self.terms.append(list(tup))
        return i

    def term(self, x):
        r = self.of_id.get(x)
        if r is not None:
            return r
        k = self.eg.okey[x]
        tag = k[0]
        if tag > 0:
            r = self.T(('M', tag, self.term(k[1]), self.term(k[2]), self.term(k[3])))
        elif tag == 0:
            r = self.T(('f', self.term(k[1]), self.term(k[2])))
        elif tag == E.KMU:
            r = self.T(('mu', k[1], self.term(k[2])))
        elif tag == E.KZ:
            r = self.T(('z', k[1]))
        else:
            r = self.T(('p', self.eg.pname[k[1]]))
        self.of_id[x] = r
        return r

    def closed_term(self, t, env):
        """interned de Bruijn term t under env (tuple of zetas) -> named term index"""
        tup = E._T[t]
        tag = tup[0]
        if tag == E.TB:
            return self.T(('z', env[tup[1]]))
        if tag == E.TP:
            return self.T(('p', tup[1]))
        if tag == E.TM:
            return self.T(('M', tup[1], self.closed_term(tup[2], env), self.closed_term(tup[3], env),
                           self.closed_term(tup[4], env)))
        if tag == E.TF:
            return self.T(('f', self.closed_term(tup[1], env), self.closed_term(tup[2], env)))
        fvs = E.tfv(t)
        k = max(env[i] for i in fvs) + 1 if fvs else 0
        return self.T(('mu', k, self.closed_term(tup[1], (k,) + tuple(env))))

    # ------------------------------------------------ equations
    def eq(self, lhs, rhs, rule, prem=(), **extra):
        sig = (lhs, rhs, rule, tuple(prem), tuple(sorted(extra.items())))
        i = self.eqidx.get(sig)
        if i is None:
            i = self.eqidx[sig] = len(self.eqs)
            d = {'lhs': lhs, 'rhs': rhs, 'rule': rule, 'prem': list(prem)}
            d.update(extra)
            self.eqs.append(d)
        return i

    def refl(self, t):
        return self.eq(t, t, 'refl')

    def sym(self, p):
        e = self.eqs[p]
        if e['lhs'] == e['rhs']:
            return p
        return self.eq(e['rhs'], e['lhs'], 'sym', [p])

    def trans(self, p, q):
        if p is None:
            return q
        a, b = self.eqs[p], self.eqs[q]
        if a['lhs'] == a['rhs']:
            return q
        if b['lhs'] == b['rhs']:
            return p
        return self.eq(a['lhs'], b['rhs'], 'trans', [p, q])

    def cong_terms(self, lt, rt, prems):
        """cong: lt and rt have the same head; prems prove their arguments equal pairwise"""
        if lt == rt:
            return self.refl(lt)
        return self.eq(lt, rt, 'cong', prems)

    # ------------------------------------------------ explanations
    def prove(self, a, b):
        """equation index proving term(a) = term(b) (a, b in the same class)"""
        if a == b:
            return self.refl(self.term(a))
        key = (a, b)
        r = self.proved.get(key)
        if r is not None:
            return r
        rb = self.proved.get((b, a))
        if rb is not None:
            r = self.sym(rb)
            self.proved[key] = r
            return r
        par = self.eg.pf_par
        # path a -> lca <- b
        anc = {}
        x, d = a, 0
        while x != -1:
            anc[x] = d
            x, d = par[x], d + 1
        y, pb = b, []
        while y not in anc:
            pb.append(y)
            y = par[y]
            assert y != -1, 'not in the same class'
        lca = y
        proof = None
        x = a
        while x != lca:
            proof = self.trans(proof, self.edge(x, par[x], self.eg.pf_why[x]))
            x = par[x]
        for y in reversed(pb):
            proof = self.trans(proof, self.sym(self.edge(y, par[y], self.eg.pf_why[y])))
        self.proved[key] = proof
        return proof

    def edge(self, x, y, why):
        """term(x) = term(y) for a forest edge"""
        kind = why[0]
        if kind == 'cong':
            return self.cong_ids(x, y)
        if kind in ('M1', 'Mn'):
            e = why[1]
            p = self.rule_M(e, kind)
            return p if x == e else self.sym(p)
        if kind in ('up', 'down'):
            e, pnode = why[1], why[2]
            p = self.rule_chain(e, pnode, kind)      # term(e) = term(pnode)
            return p if x == e else self.sym(p)
        if kind == 'fold':
            m = why[2]
            u = y if x == m else x
            p = self.eq(self.term(m), self.term(u), 'fold')
            return p if x == m else self.sym(p)
        if kind == 'lem':
            lab, m = why[3], why[4]
            u = y if x == m else x
            p = self.eq(self.term(m), self.term(u), 'lemma', scheme=lab[0], mask=lab[1])
            return p if x == m else self.sym(p)
        raise ValueError(why)

    def cong_ids(self, x, y):
        kx, ky = self.eg.okey[x], self.eg.okey[y]
        assert kx[0] == ky[0], (kx, ky)
        tag = kx[0]
        if tag > 0:
            prems = [self.prove(kx[j], ky[j]) for j in (1, 2, 3)]
        elif tag == 0:
            prems = [self.prove(kx[j], ky[j]) for j in (1, 2)]
        elif tag == E.KMU:
            assert kx[1] == ky[1]
            prems = [self.prove(kx[2], ky[2])]
        else:
            assert kx == ky
            prems = []
        return self.cong_terms(self.term(x), self.term(y), prems)

    def rule_M(self, e, kind):
        """M1(a,b,c) = a using b = c;  Mn(a,b,c) = c using a = b"""
        i, a0, b0, c0 = self.eg.okey[e]
        A, B, C = self.term(a0), self.term(b0), self.term(c0)
        if kind == 'M1':
            # M1(a,b,c) = M1(a,b,b) = a
            q = self.prove(c0, b0)
            mid = self.T(('M', 1, A, B, B))
            s1 = self.cong_terms(self.term(e), mid, [self.refl(A), self.refl(B), q])
            s2 = self.eq(mid, A, 'ax', name='M1 x y y = x')
            return self.trans(s1, s2)
        n = self.eg.n
        q = self.prove(b0, a0)
        mid = self.T(('M', n, A, A, C))
        s1 = self.cong_terms(self.term(e), mid, [self.refl(A), q, self.refl(C)])
        s2 = self.eq(mid, C, 'ax', name=f'M{n} x x y = y')
        return self.trans(s1, s2)

    def rule_chain(self, e, pnode, kind):
        """term(e) = term(pnode) for the chain rule Mi x x y = M(i+1) x y y"""
        i, a0, b0, c0 = self.eg.okey[e]
        A, B, C = self.term(a0), self.term(b0), self.term(c0)
        pk = self.eg.okey[pnode]
        if kind == 'up':
            # e = Mi(a,b,c) with a = b;  p = M(i+1)(a', c', c'')
            q = self.prove(b0, a0)
            m1 = self.T(('M', i, A, A, C))
            m2 = self.T(('M', i + 1, A, C, C))
            s1 = self.cong_terms(self.term(e), m1, [self.refl(A), q, self.refl(C)])
            s2 = self.eq(m1, m2, 'ax', name=f'M{i} x x y = M{i+1} x y y')
            s3 = self.cong_terms(m2, self.term(pnode), [self.prove(a0, pk[1]), self.prove(c0, pk[2]),
                                                        self.prove(c0, pk[3])])
            return self.trans(self.trans(s1, s2), s3)
        # down: e = Mi(a,b,c) with b = c;  p = M(i-1)(a', a'', c')
        q = self.prove(c0, b0)
        m1 = self.T(('M', i, A, B, B))
        m2 = self.T(('M', i - 1, A, A, B))
        s1 = self.cong_terms(self.term(e), m1, [self.refl(A), self.refl(B), q])
        s2 = self.eq(m1, m2, 'ax', name=f'M{i} x y y = M{i-1} x x y')
        s3 = self.cong_terms(m2, self.term(pnode), [self.prove(a0, pk[1]), self.prove(a0, pk[2]),
                                                    self.prove(b0, pk[3])])
        return self.trans(self.trans(s1, s2), s3)


def explain_to_json(eg, a, b, path, meta=None):
    X = Explainer(eg)
    goal = X.prove(a, b)
    out = {'meta': meta or {}, 'n': eg.n, 'terms': X.terms, 'eqs': X.eqs, 'goal': goal,
           'goal_lhs': X.eqs[goal]['lhs'], 'goal_rhs': X.eqs[goal]['rhs']}
    with open(path, 'w') as f:
        json.dump(out, f)
    return out


def dump(eg, ids, path):
    x, om = ids[0], ids[1]
    return explain_to_json(eg, x, om, path, {'claim': 'x = mu z. z'})
