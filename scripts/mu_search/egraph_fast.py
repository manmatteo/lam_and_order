"""
egraph_fast -- fast reimplementation of mu_egraph.py (same rules, same bounds, same API surface).

Rules (unchanged): the HM_n chain  M1 x y y = x,  Mi x x y = M(i+1) x y y,  Mn x x y = y;
fold  mu z.t = t[mu z.t/z];  mu-congruence via opened bodies (a mu-node is ('mu', k, class of the body
opened at the eigenvariable zeta_k));  generation-bounded unfolding (max_gen);  at most 6 syntactic
closures kept per mu-node;  optional lemma schemes applied to mu-nodes of generation < lem_gen.

What is different (speed only -- the e-graph evolves exactly as in mu_egraph, round by round, including
the order of every closure list, so the same <= 6 closures are kept; verified by egraph_fast_check.py):
  * terms are interned (hash-consed) integer ids; shift / instantiate / free-variable sets / occurrence
    counts are memoised, and a term with no loose index >= cut is returned unchanged without traversal
    (mu_egraph spent ~85% of its time re-shifting big tuple terms);
  * insert(t, env, gen) is memoised on (term, env).  Re-inserting a term at a generation >= the one it was
    last inserted at changes nothing durable in mu_egraph (its nodes already have gen <= that, its
    closures are attached or were dropped from a full list, and full lists never shrink).  It does create
    transient duplicates when keys are stale (between a union and the next rebuild), and those decide the
    order of merged closure lists; so while stale keys exist (exact=True, the default) the re-insert is
    replayed as a DAG walk that makes exactly those duplicates.  exact=False skips the replay (about 4x
    faster; same rules and bounds, but ties in closure retention may then be broken differently);
  * the rebuild is a worklist congruence closure that replays mu_egraph's full re-hashing passes exactly:
    only stale nodes and their collision partners are visited, in scan order (a heap), and a node made
    stale by a union in a pass is handled in that pass or the next exactly as a full pass would;
  * a round only scans the nodes that changed since they were last scanned (new, re-keyed, merged,
    generation lowered, closure attached); for every other node mu_egraph's scan yields only no-ops;
    the scan order is mu_egraph's dict order (= min creation index of the merged members).
  * optional explain=True records a proof forest (Nieuwenhuis-Oliveras style: every union between two
    witness term nodes with its reason) from which egraph_fast_explain.py extracts a checkable equational
    proof; it does not change the evolution of the e-graph.

Public API (drop-in for the parts of mu_egraph the scripts use):
  EGraph(n, max_gen=5, max_nodes=200000, explain=False, exact=True)
      .insert(t, env=(), gen=0) -> id     t: old-style tuple term or an interned term id
      .union(a, b) .rebuild() .step() .saturate(max_rounds=60, stop=None) .eq(a, b) .find(a)
      .atoms_collapsed()  .hc (len(eg.hc) = node count)  .nodes()
  EGraphRD(n, max_gen=5, rd_gen=2, max_nodes=200000, dual=True)      (as mu_egraph.EGraphRD)
  EGraphL(n, max_gen, lem_gen, max_nodes, schemes)                    (as search_n4_lemmas.EGraphL)
  EGraphCat(n, max_gen, lem_gen, max_nodes)                           (as search2.EGraphCat)
  EGraphLemma: base class; override lemma_instances(T) -> list of (instance term id, label).
  run_n4_lemmas(...)                                                   (as search_n4_lemmas.run)
plus the tuple-term builders of mu_egraph (X, M, F, mu, b, OMEGA, diag_of, dbl_of, shift, subst, ...),
so `sys.modules['mu_egraph'] = egraph_fast` runs calibrate.py / calibrate_rd.py / check_hm3_rfd.py.
"""
import heapq
import sys

sys.setrecursionlimit(200000)

# =============================================================== old-style tuple terms (as mu_egraph)
def shift(t, d, cut=0):
    tag = t[0]
    if tag == 'b':
        return ('b', t[1] + d) if t[1] >= cut else t
    if tag == 'p':
        return t
    if tag == 'mu':
        return ('mu', shift(t[1], d, cut + 1))
    if tag == 'M':
        return ('M', t[1]) + tuple(shift(s, d, cut) for s in t[2:])
    if tag == 'f':
        return ('f',) + tuple(shift(s, d, cut) for s in t[1:])
    raise ValueError(t)


def subst(t, j, s):
    tag = t[0]
    if tag == 'b':
        return s if t[1] == j else t
    if tag == 'p':
        return t
    if tag == 'mu':
        return ('mu', subst(t[1], j + 1, shift(s, 1)))
    if tag == 'M':
        return ('M', t[1]) + tuple(subst(u, j, s) for u in t[2:])
    if tag == 'f':
        return ('f',) + tuple(subst(u, j, s) for u in t[1:])
    raise ValueError(t)


def unfold(T):
    assert T[0] == 'mu'
    return shift(subst(T[1], 0, shift(T, 1)), -1)


def free_idx(t, depth=0, acc=None):
    if acc is None:
        acc = set()
    tag = t[0]
    if tag == 'b':
        if t[1] >= depth:
            acc.add(t[1] - depth)
    elif tag == 'mu':
        free_idx(t[1], depth + 1, acc)
    elif tag == 'M':
        for s in t[2:]:
            free_idx(s, depth, acc)
    elif tag == 'f':
        for s in t[1:]:
            free_idx(s, depth, acc)
    return acc


X = ('p', 'x')
def M(i, a, b, c): return ('M', i, a, b, c)
def F(a, b): return ('f', a, b)
def mu(body): return ('mu', body)
def b(i): return ('b', i)
OMEGA = mu(b(0))


def diag_of(f2):
    return mu(f2(b(0), b(0)))


def dbl_of(f2):
    return mu(mu(f2(b(1), b(0))))


def occurrences(t, depth=0, path=()):
    tag = t[0]
    if tag == 'b':
        return [path] if t[1] == depth else []
    if tag == 'p':
        return []
    if tag == 'mu':
        return occurrences(t[1], depth + 1, path + (1,))
    if tag == 'M':
        return [p for k in (2, 3, 4) for p in occurrences(t[k], depth, path + (k,))]
    if tag == 'f':
        return [p for k in (1, 2) for p in occurrences(t[k], depth, path + (k,))]
    raise ValueError(t)


def replace_paths(t, repl, depth=0, path=()):
    if path in repl:
        return repl[path](depth)
    tag = t[0]
    if tag in ('b', 'p'):
        return t
    if tag == 'mu':
        return ('mu', replace_paths(t[1], repl, depth + 1, path + (1,)))
    if tag == 'M':
        return ('M', t[1]) + tuple(replace_paths(t[k], repl, depth, path + (k,)) for k in (2, 3, 4))
    if tag == 'f':
        return ('f',) + tuple(replace_paths(t[k], repl, depth, path + (k,)) for k in (1, 2))
    raise ValueError(t)


# =============================================================== interned terms
# term id -> tuple:  (TP, name) | (TB, i) | (TM, i, a, b, c) | (TF, a, b) | (TMU, body)
TP, TB, TM, TF, TMU = 0, 1, 2, 3, 4
_T = []            # id -> tuple
_TI = {}           # tuple -> id
_MF = []           # id -> 1 + max loose de Bruijn index (0 if closed)


def mk(tup):
    i = _TI.get(tup)
    if i is not None:
        return i
    i = len(_T)
    tag = tup[0]
    if tag == TM:
        a, b_, c = _MF[tup[2]], _MF[tup[3]], _MF[tup[4]]
        mf = a if a >= b_ else b_
        if c > mf:
            mf = c
    elif tag == TMU:
        mf = _MF[tup[1]] - 1
        if mf < 0:
            mf = 0
    elif tag == TF:
        a, b_ = _MF[tup[1]], _MF[tup[2]]
        mf = a if a >= b_ else b_
    elif tag == TB:
        mf = tup[1] + 1
    else:
        mf = 0
    _T.append(tup)
    _MF.append(mf)
    _TI[tup] = i
    return i


def intern(t):
    """old-style tuple term -> term id"""
    if isinstance(t, int):
        return t
    tag = t[0]
    if tag == 'M':
        return mk((TM, t[1], intern(t[2]), intern(t[3]), intern(t[4])))
    if tag == 'f':
        return mk((TF, intern(t[1]), intern(t[2])))
    if tag == 'mu':
        return mk((TMU, intern(t[1])))
    if tag == 'b':
        return mk((TB, t[1]))
    if tag == 'p':
        return mk((TP, t[1]))
    raise ValueError(t)


def to_tuple(i):
    """term id -> old-style tuple term"""
    tup = _T[i]
    tag = tup[0]
    if tag == TM:
        return ('M', tup[1], to_tuple(tup[2]), to_tuple(tup[3]), to_tuple(tup[4]))
    if tag == TF:
        return ('f', to_tuple(tup[1]), to_tuple(tup[2]))
    if tag == TMU:
        return ('mu', to_tuple(tup[1]))
    if tag == TB:
        return ('b', tup[1])
    return ('p', tup[1])


_SH = {}


def tshift(t, d, cut=0):
    """shift loose indices >= cut by d (same as mu_egraph.shift)"""
    if _MF[t] <= cut:
        return t
    key = (t, d, cut)
    r = _SH.get(key)
    if r is None:
        tup = _T[t]
        tag = tup[0]
        if tag == TB:
            r = mk((TB, tup[1] + d))
        elif tag == TM:
            r = mk((TM, tup[1], tshift(tup[2], d, cut), tshift(tup[3], d, cut), tshift(tup[4], d, cut)))
        elif tag == TF:
            r = mk((TF, tshift(tup[1], d, cut), tshift(tup[2], d, cut)))
        else:
            r = mk((TMU, tshift(tup[1], d, cut + 1)))
        _SH[key] = r
    return r


_IN = {}


def tinst(t, j, s):
    """t with index j replaced by shift(s, j) and loose indices > j decremented."""
    if _MF[t] <= j:
        return t
    key = (t, j, s)
    r = _IN.get(key)
    if r is None:
        tup = _T[t]
        tag = tup[0]
        if tag == TB:
            i = tup[1]
            r = tshift(s, j, 0) if i == j else mk((TB, i - 1))
        elif tag == TM:
            r = mk((TM, tup[1], tinst(tup[2], j, s), tinst(tup[3], j, s), tinst(tup[4], j, s)))
        elif tag == TF:
            r = mk((TF, tinst(tup[1], j, s), tinst(tup[2], j, s)))
        else:
            r = mk((TMU, tinst(tup[1], j + 1, s)))
        _IN[key] = r
    return r


_UF = {}


def tunfold(T):
    """mu.body -> body[mu.body / 0]  (same term as mu_egraph.unfold)"""
    r = _UF.get(T)
    if r is None:
        r = _UF[T] = tinst(_T[T][1], 0, T)
    return r


_FV = {}


def tfv(t):
    """sorted tuple of the loose indices of t"""
    r = _FV.get(t)
    if r is None:
        if _MF[t] == 0:
            r = ()
        else:
            tup = _T[t]
            tag = tup[0]
            if tag == TB:
                r = (tup[1],)
            elif tag == TM:
                r = tuple(sorted(set(tfv(tup[2])) | set(tfv(tup[3])) | set(tfv(tup[4]))))
            elif tag == TF:
                r = tuple(sorted(set(tfv(tup[1])) | set(tfv(tup[2]))))
            elif tag == TMU:
                r = tuple(i - 1 for i in tfv(tup[1]) if i >= 1)
            else:
                r = ()
        _FV[t] = r
    return r


_OC = {}


def occ_count(t, d):
    """number of occurrences of index d in t (as len(mu_egraph.occurrences) at depth d)"""
    if _MF[t] <= d:
        return 0
    key = (t, d)
    r = _OC.get(key)
    if r is None:
        tup = _T[t]
        tag = tup[0]
        if tag == TB:
            r = 1 if tup[1] == d else 0
        elif tag == TM:
            r = occ_count(tup[2], d) + occ_count(tup[3], d) + occ_count(tup[4], d)
        elif tag == TF:
            r = occ_count(tup[1], d) + occ_count(tup[2], d)
        elif tag == TMU:
            r = occ_count(tup[1], d + 1)
        else:
            r = 0
        _OC[key] = r
    return r


# templates: residual builders r(A, z) evaluated on placeholder parameters
_PA, _PZ = ('p', '\x00A'), ('p', '\x00Z')
PA, PZ = None, None
_TS = {}


def template(rfun):
    """term id of rfun(A, z) with placeholder parameters for A and z (rfun must be a pure builder)"""
    return intern(rfun(_PA, _PZ))


def tmpl_inst(tp, A, Z):
    """replace the placeholders in template tp by the terms A and Z (plain replacement, no shifting,
    exactly what calling the builder on A and Z gives)"""
    global PA, PZ
    if PA is None:
        PA, PZ = intern(_PA), intern(_PZ)
    if tp == PA:
        return A
    if tp == PZ:
        return Z
    key = (tp, A, Z)
    r = _TS.get(key)
    if r is None:
        tup = _T[tp]
        tag = tup[0]
        if tag == TM:
            r = mk((TM, tup[1], tmpl_inst(tup[2], A, Z), tmpl_inst(tup[3], A, Z), tmpl_inst(tup[4], A, Z)))
        elif tag == TF:
            r = mk((TF, tmpl_inst(tup[1], A, Z), tmpl_inst(tup[2], A, Z)))
        elif tag == TMU:
            r = mk((TMU, tmpl_inst(tup[1], A, Z)))
        else:
            r = tp
        _TS[key] = r
    return r


def occ_replace(t, d, T, reps, ctr):
    """replace the occurrences of index d in t, in mu_egraph.occurrences order, the j-th one by the
    template reps[j] instantiated with A := shift(T, d'+1), z := b(d') at its binder depth d'."""
    if occ_count(t, d) == 0:
        return t
    tup = _T[t]
    tag = tup[0]
    if tag == TB:
        j = ctr[0]
        ctr[0] = j + 1
        return tmpl_inst(reps[j], tshift(T, d + 1), mk((TB, d)))
    if tag == TM:
        return mk((TM, tup[1], occ_replace(tup[2], d, T, reps, ctr), occ_replace(tup[3], d, T, reps, ctr),
                   occ_replace(tup[4], d, T, reps, ctr)))
    if tag == TF:
        return mk((TF, occ_replace(tup[1], d, T, reps, ctr), occ_replace(tup[2], d, T, reps, ctr)))
    if tag == TMU:
        return mk((TMU, occ_replace(tup[1], d + 1, T, reps, ctr)))
    return t


def masked_instances(T, rA, rB, mask_from, max_occ):
    """[(instance, mask)] for mask in range(mask_from, 2^k): occurrence j of the bound variable of T gets
    template rB if bit j of mask is set, else rA (k = number of occurrences; [] if k = 0 or k > max_occ)."""
    body = _T[T][1]
    k = occ_count(body, 0)
    if k == 0 or k > max_occ:
        return []
    out = []
    for mask in range(mask_from, 2 ** k):
        reps = tuple(rB if mask >> j & 1 else rA for j in range(k))
        out.append((mk((TMU, occ_replace(body, 0, T, reps, [0]))), mask))
    return out


# environments (tuples of zeta indices, innermost first) are interned too
_ENV = [()]
_ENVI = {(): 0}
_ENVC = {}
EBITS = 24
EMASK = (1 << EBITS) - 1


def env_cons(k, eid):
    key = (k << EBITS) | eid
    r = _ENVC.get(key)
    if r is None:
        tup = (k,) + _ENV[eid]
        r = _ENVI.get(tup)
        if r is None:
            r = len(_ENV)
            assert r <= EMASK
            _ENV.append(tup)
            _ENVI[tup] = r
        _ENVC[key] = r
    return r


def env_id(env):
    env = tuple(env)
    r = _ENVI.get(env)
    if r is None:
        r = len(_ENV)
        _ENV.append(env)
        _ENVI[env] = r
    return r


def closure_term(cl):
    return cl >> EBITS


def closure_env(cl):
    return _ENV[cl & EMASK]


# =============================================================== the e-graph
# node keys (ints only):  M_i: (i, a, b, c), i >= 1 | f: (0, a, b) | mu: (-1, k, c) | zeta: (-2, k) | param: (-3, pid)
KMU, KZ, KP = -1, -2, -3


class EGraph:
    def __init__(self, n, max_gen=5, max_nodes=200000, explain=False, exact=True):
        self.n = n
        self.exact = exact    # replay mu_egraph's transient duplicates (bit-exact closure order)
        self.max_gen = max_gen
        self.max_nodes = max_nodes
        self.max_closures = 6
        self.explain = explain
        self.uf = []          # id -> union-find parent (root = min id of the class)
        self.key = []         # id -> current key (None: dead / not a hash-consed node)
        self.gen = []         # id -> generation
        self.clos = []        # id -> closure list (mu-nodes) or None
        self.pos = []         # id -> scan-order position (min creation index of the merged members)
        self.par = []         # class root -> list of node ids having a child in the class
        self.hc = {}          # key -> node id
        self.memo = {}        # closure-style key (term << EBITS | env) -> (id, gen)
        self.folded = set()
        self.touched = set()  # nodes to (re)scan in the next base step
        self.lem_track = False
        self.touched_lem = set()
        self.pend = []        # nodes to re-key in the next rebuild
        self.dirty = True
        self.pid = {}
        self.pname = []
        self.rounds = 0
        self._seen = {}
        self._pass = 0
        self.on_tick = None   # optional callback(eg), called every 20000 applied rule instances
        if explain:
            self.okey = []    # id -> key as created (children = ids of the exact subterms)
            self.uncanon = {}
            self.pf_par = []
            self.pf_why = []
            self.csize = []

    # ------------------------------------------------ union-find
    def find(self, a):
        uf = self.uf
        p = uf[a]
        while p != a:
            gp = uf[p]
            if gp == p:
                return p
            uf[a] = gp
            a = gp
            p = uf[a]
        return a

    def eq(self, a, b):
        return self.find(a) == self.find(b)

    def _pidx(self, name):
        r = self.pid.get(name)
        if r is None:
            r = self.pid[name] = len(self.pname)
            self.pname.append(name)
        return r

    def _new_id(self, ck, g, clos):
        q = len(self.uf)
        self.uf.append(q)
        self.key.append(ck)
        self.gen.append(g)
        self.clos.append(clos)
        self.pos.append(q)
        self.par.append(None)
        if self.explain:
            self.okey.append(None)
            self.pf_par.append(-1)
            self.pf_why.append(None)
            self.csize.append(1)
        return q

    # ------------------------------------------------ nodes
    def add(self, okey, g, closure=None):
        find = self.find
        tag = okey[0]
        if tag > 0:
            ck = (tag, find(okey[1]), find(okey[2]), find(okey[3]))
        elif tag == 0:
            ck = (0, find(okey[1]), find(okey[2]))
        elif tag == KMU:
            ck = (KMU, okey[1], find(okey[2]))
        else:
            ck = okey
        q = self.hc.get(ck)
        if q is None:
            q = self._new_id(ck, g, ([closure] if closure is not None else []) if tag == KMU else None)
            self.hc[ck] = q
            par = self.par
            if tag > 0:
                cs = {ck[1], ck[2], ck[3]}
            elif tag == 0:
                cs = {ck[1], ck[2]}
            elif tag == KMU:
                cs = (ck[2],)
            else:
                cs = ()
            for c in cs:
                l = par[c]
                if l is None:
                    par[c] = [q]
                else:
                    l.append(q)
            self.touched.add(q)
            if self.lem_track and tag == KMU:
                self.touched_lem.add(q)
            self.dirty = True
            if self.explain:
                self.okey[q] = okey
                if okey not in self.uncanon:
                    self.uncanon[okey] = q
            return q
        tch = False
        if g < self.gen[q]:
            self.gen[q] = g
            tch = True
        if closure is not None:
            cl = self.clos[q]
            if len(cl) < self.max_closures and closure not in cl:
                cl.append(closure)
                tch = True
        if tch:
            self.touched.add(q)
            if self.lem_track and tag == KMU:
                self.touched_lem.add(q)
        if self.explain:
            # return a term node denoting exactly okey, in the class of q (which is what the
            # non-explain engine returns; during a phase q may be a transient duplicate)
            r = find(q)
            t = self.uncanon.get(okey)
            if t is None or find(t) != r:
                # a term node outside the hash table, equal to q by congruence
                t2 = self._new_id(None, g, None)
                self.okey[t2] = okey
                if t is None:
                    self.uncanon[okey] = t2
                t = t2
                self.uf[t] = r
                self.csize[r] += 1
                self.pf_par[t] = q
                self.pf_why[t] = ('cong',)
            return t
        return q

    def _ins(self, t, eid, g):
        mkey = (t << EBITS) | eid
        m = self.memo.get(mkey)
        if m is not None and m[1] <= g:
            if not self.pend or not self.exact:
                # no stale key in the hash table: mu_egraph's re-insert would find every node
                return m[0]
            # some keys are stale (unions since the last rebuild): mu_egraph's re-insert walks the term
            # and creates transient duplicates of the stale nodes (merged back at the next rebuild);
            # they matter for the order of closure lists, so replay that walk exactly
            return self._walk(t, eid, g, {})
        tup = _T[t]
        tag = tup[0]
        if tag == TM:
            r = self.add((tup[1], self._ins(tup[2], eid, g), self._ins(tup[3], eid, g),
                          self._ins(tup[4], eid, g)), g)
        elif tag == TMU:
            fvs = tfv(t)
            if fvs:
                env = _ENV[eid]
                k = max([env[i] for i in fvs]) + 1
            else:
                k = 0
            bc = self._ins(tup[1], env_cons(k, eid), g)
            r = self.add((KMU, k, bc), g, mkey)
        elif tag == TF:
            r = self.add((0, self._ins(tup[1], eid, g), self._ins(tup[2], eid, g)), g)
        elif tag == TB:
            r = self.add((KZ, _ENV[eid][tup[1]]), g)
        else:
            r = self.add((KP, self._pidx(tup[1])), g)
        self.memo[mkey] = (r, g)
        return r

    def _walk(self, t, eid, g, wm):
        """mu_egraph.insert of an already inserted term (every subterm is memoised at gen <= g), with a
        per-walk memo: within one walk a repeated subterm finds the node its first visit found or made."""
        mkey = (t << EBITS) | eid
        r = wm.get(mkey)
        if r is not None:
            return r
        tup = _T[t]
        tag = tup[0]
        if tag == TM:
            r = self.add((tup[1], self._walk(tup[2], eid, g, wm), self._walk(tup[3], eid, g, wm),
                          self._walk(tup[4], eid, g, wm)), g)
        elif tag == TMU:
            fvs = tfv(t)
            if fvs:
                env = _ENV[eid]
                k = max([env[i] for i in fvs]) + 1
            else:
                k = 0
            bc = self._walk(tup[1], env_cons(k, eid), g, wm)
            r = self.add((KMU, k, bc), g, mkey)
        elif tag == TF:
            r = self.add((0, self._walk(tup[1], eid, g, wm), self._walk(tup[2], eid, g, wm)), g)
        elif tag == TB:
            r = self.add((KZ, _ENV[eid][tup[1]]), g)
        else:
            r = self.add((KP, self._pidx(tup[1])), g)
        wm[mkey] = r
        return r

    def insert(self, t, env=(), gen=0):
        """insert an old-style tuple term (or term id) under env; returns an id of its class
        (in explain mode: the id of the exact term node)."""
        r = self._ins(intern(t), env_id(env), gen)
        return r if self.explain else self.find(r)

    def insert_id(self, t, env=(), gen=0):
        return self._ins(t, env_id(env), gen)

    # ------------------------------------------------ union / rebuild
    def union(self, a, b, why=None):
        uf = self.uf
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return False
        if self.explain:
            self._pf_link(a, b, why, ra, rb)
        if ra > rb:
            ra, rb = rb, ra
        uf[rb] = ra
        lp = self.par[rb]
        if lp:
            key = self.key
            lp = [x for x in lp if key[x] is not None]
            self.pend.extend(lp)
            pr = self.par[ra]
            if pr is None:
                self.par[ra] = lp
            elif len(pr) >= len(lp):
                pr.extend(lp)
            else:
                lp.extend(pr)
                self.par[ra] = lp
        self.par[rb] = None
        self.dirty = True
        return True

    def _pf_link(self, a, b, why, ra, rb):
        cs = self.csize
        sa, sb = cs[ra], cs[rb]
        if sa > sb:                      # re-root the smaller tree
            a, b = b, a
        par, whys = self.pf_par, self.pf_why
        prev, pw, x = b, why, a
        while x != -1:
            nx, nw = par[x], whys[x]
            par[x], whys[x] = prev, pw
            prev, pw, x = x, nw, nx
        root = ra if ra < rb else rb
        cs[root] = sa + sb

    def rebuild(self):
        """Congruence closure, replaying mu_egraph.rebuild exactly.  mu_egraph makes full passes over the
        hash table in scan order (re-canonicalising every node, merging a node into the first node of the
        pass with the same key, union-ing immediately) until a pass makes no union.  Only stale nodes and
        their collision partners do anything in such a pass, so they are visited in scan order with a heap;
        a node made stale by a union in the pass is handled later in the same pass if it comes after the
        current position, else in the next pass -- as in the full passes.  Merged closure lists therefore
        come out in mu_egraph's order."""
        pend = self.pend
        if not pend:
            return
        key, hc, find = self.key, self.hc, self.find
        gen, pos, clos = self.gen, self.pos, self.clos
        touched, tl = self.touched, (self.touched_lem if self.lem_track else None)
        mc = self.max_closures
        seen = self._seen
        heappush, heappop = heapq.heappush, heapq.heappop
        cur = list(pend)
        pend.clear()
        while cur:
            self._pass += 1
            pid = self._pass
            heap = [(pos[e], e) for e in cur]
            heapq.heapify(heap)
            nxt = []
            PL = {}                 # keys placed in this pass -> node
            changed = False
            while heap:
                p, e = heappop(heap)
                k = key[e]
                if k is None or seen.get(e) == pid:
                    continue
                seen[e] = pid
                tag = k[0]
                if tag > 0:
                    cn = (tag, find(k[1]), find(k[2]), find(k[3]))
                elif tag == 0:
                    cn = (0, find(k[1]), find(k[2]))
                elif tag == KMU:
                    cn = (KMU, k[1], find(k[2]))
                else:
                    cn = k
                if hc.get(k) == e:
                    del hc[k]
                f = PL.get(cn)
                if f is None:
                    f = hc.get(cn)
                    if f is not None and pos[f] > p:
                        # f is not stale and comes later in the pass: it will merge into e there
                        heappush(heap, (pos[f], f))
                        f = None
                if f is None:
                    PL[cn] = e
                    if cn != k:
                        key[e] = cn
                        touched.add(e)
                        if tl is not None and tag == KMU:
                            tl.add(e)
                    continue
                # e has the key of f, which was placed earlier in this pass: merge e into f
                key[e] = None
                if gen[e] < gen[f]:
                    gen[f] = gen[e]
                if tag == KMU:
                    lf = clos[f]
                    for cl in clos[e]:
                        if len(lf) >= mc:
                            break
                        if cl not in lf:
                            lf.append(cl)
                    clos[e] = None
                touched.add(f)
                if tl is not None and tag == KMU:
                    tl.add(f)
                if find(e) != find(f):
                    self.union(f, e, ('cong',))
                    changed = True
                    for x in pend:
                        if pos[x] > p:
                            heappush(heap, (pos[x], x))
                        else:
                            nxt.append(x)
                    pend.clear()
            for kk, ee in PL.items():
                hc[kk] = ee
            if not changed:
                break
            cur = nxt
        pend.clear()

    # ------------------------------------------------ rounds
    def step(self):
        """One round of rule application.  Returns True if anything changed."""
        self.dirty = False
        n = self.n
        key, gen, clos, pos = self.key, self.gen, self.clos, self.pos
        expl = self.explain
        okey = self.okey if expl else None
        folded = self.folded
        mg = self.max_gen
        order = [e for e in self.touched if key[e] is not None]
        self.touched = set()
        order.sort(key=pos.__getitem__)
        todo_union, todo_add = [], []
        for e in order:
            k = key[e]
            tag = k[0]
            if tag > 0:
                i, a, b_, c = k
                g = gen[e]
                if i == 1 and b_ == c:
                    todo_union.append((e, (okey[e][1] if expl else a), ('M1', e)))
                if a == b_:
                    if i == n:
                        todo_union.append((e, (okey[e][3] if expl else c), ('Mn', e)))
                    else:
                        todo_add.append((0, (i + 1, a, c, c), g, e, 'up'))
                if b_ == c and i >= 2:
                    todo_add.append((0, (i - 1, a, a, c), g, e, 'down'))
            elif tag == KMU:
                g = gen[e]
                if g < mg:
                    for cl in clos[e]:
                        if cl in folded:
                            continue
                        folded.add(cl)
                        todo_add.append((1, cl, g + 1, e, None))
        for e, w, why in todo_union:
            self.union(e, w, why)
        hc = self.hc
        cap = self.max_nodes
        memo = self.memo
        tick = self.on_tick
        for idx, (kind, x, g, e, d) in enumerate(todo_add):
            if tick is not None and idx % 20000 == 19999:
                tick(self)
            if len(hc) > cap:
                for it in todo_add[idx:]:
                    if it[0] == 0:
                        self.touched.add(it[3])
                break
            if kind == 0:
                p = self.add(x, g)
                self.union(p, e, (d, e, p))
            else:
                u = self._ins(tunfold(x >> EBITS), x & EMASK, g)
                m = memo[x][0]
                self.union(u, m, ('fold', x, m))
        self.rebuild()
        self.rounds += 1
        return self.dirty

    def saturate(self, max_rounds=60, stop=None):
        for r in range(max_rounds):
            changed = self.step()
            if stop is not None and stop(self):
                return r + 1, 'stopped'
            if not changed:
                return r + 1, 'saturated'
            if len(self.hc) > self.max_nodes:
                return r + 1, 'node limit'
        return max_rounds, 'round limit'

    # ------------------------------------------------ inspection
    def nodes(self):
        return len(self.hc)

    def atoms_collapsed(self):
        """True if two distinct atoms (parameters / zetas) share a class."""
        seen = {}
        for k, q in self.hc.items():
            if k[0] in (KZ, KP):
                node = ('z', k[1]) if k[0] == KZ else ('p', self.pname[k[1]])
                c = self.find(q)
                if c in seen and seen[c] != node:
                    return (seen[c], node)
                seen[c] = node
        return None

    def stats(self):
        return {'nodes': len(self.hc), 'ids': len(self.uf), 'terms': len(_T), 'memo': len(self.memo),
                'folded': len(self.folded)}


# =============================================================== lemma schemes
class EGraphLemma(EGraph):
    """EGraph plus lemma schemes: after each base step, every mu-node of generation < lem_gen gets, for
    each of its closures (T, env) not yet processed, every instance u in lemma_instances(T) inserted
    under env at generation gen+1 and merged with it (as the step() of search2 / search_n4_lemmas)."""
    def __init__(self, n, max_gen, lem_gen, max_nodes, explain=False, exact=True):
        super().__init__(n, max_gen, max_nodes, explain, exact)
        self.lem_gen = lem_gen
        self.done = set()
        self.lem_track = self.lemmas_enabled()
        self._lmemo = {}

    def lemmas_enabled(self):
        return True

    def lemma_instances(self, T):
        """list of (instance term id, label) for the closure term T"""
        raise NotImplementedError

    def _linst(self, T):
        r = self._lmemo.get(T)
        if r is None:
            r = self._lmemo[T] = self.lemma_instances(T)
        return r

    def step(self):
        changed = super().step()
        if not self.lem_track:
            return changed
        key, gen, clos, pos = self.key, self.gen, self.clos, self.pos
        lg = self.lem_gen
        order = [e for e in self.touched_lem if key[e] is not None and gen[e] < lg]
        self.touched_lem = set()
        order.sort(key=pos.__getitem__)
        done = self.done
        todo = []
        for e in order:
            g1 = gen[e] + 1
            for cl in clos[e]:
                if cl in done:
                    continue
                done.add(cl)
                eid = cl & EMASK
                for u, lab in self._linst(cl >> EBITS):
                    todo.append((u, eid, g1, cl, lab))
        hc, cap, memo = self.hc, self.max_nodes, self.memo
        tick = self.on_tick
        for idx, (u, eid, g, cl, lab) in enumerate(todo):
            if tick is not None and idx % 20000 == 19999:
                tick(self)
            if len(hc) > cap:
                break
            x = self._ins(u, eid, g)
            m = memo[cl][0]
            self.union(x, m, ('lem', cl, u, lab, m))
        if todo:
            self.rebuild()
            return True
        return changed


_TA = None


def _tA():
    global _TA
    if _TA is None:
        _TA = template(lambda A, z: A)
    return _TA


class EGraphRD(EGraphLemma):
    """as mu_egraph.EGraphRD: residual diagonal A = mu z. f(A, h_A z), h_A z = M2 A A z (dual M2 z A A)"""
    def __init__(self, n, max_gen=5, rd_gen=2, max_nodes=200000, dual=True, explain=False, exact=True):
        self.dual = dual
        super().__init__(n, max_gen, rd_gen, max_nodes, explain, exact)
        self.rd_gen = rd_gen
        self._h = template(lambda A, z: M(2, A, A, z))
        self._hd = template(lambda A, z: M(2, z, A, A))

    def lemmas_enabled(self):
        return self.n >= 3

    def lemma_instances(self, T):
        out = []
        for d in ((False, True) if self.dual else (False,)):
            for u, mask in masked_instances(T, _tA(), self._hd if d else self._h, 1, 5):
                out.append((u, ('RD' + ('*' if d else ''), mask)))
        return out


RES = {
    'L0': lambda A, z: M(2, A, A, z),
    'L0s': lambda A, z: M(3, z, A, A),
    'L1': lambda A, z: M(3, A, A, M(3, A, A, z)),
    'L1s': lambda A, z: M(2, M(2, z, A, A), A, A),
}


class EGraphL(EGraphLemma):
    """as search_n4_lemmas.EGraphL: schemes A = mu z. body[A or r_A(z) per occurrence], r from RES"""
    def __init__(self, n, max_gen, lem_gen, max_nodes, schemes, res=None, explain=False, exact=True):
        super().__init__(n, max_gen, lem_gen, max_nodes, explain, exact)
        res = RES if res is None else res
        self.schemes = list(schemes)
        self._tp = [(nm, template(res[nm])) for nm in self.schemes]

    def lemma_instances(self, T):
        out = []
        for nm, tp in self._tp:
            for u, mask in masked_instances(T, _tA(), tp, 1, 4):
                out.append((u, (nm, mask)))
        return out


CAT_R = {
    'A': lambda A, z: A,
    'M1(A,z,A)': lambda A, z: M(1, A, z, A), 'M2(A,z,A)': lambda A, z: M(2, A, z, A),
    'M2(A,z,z)': lambda A, z: M(2, A, z, z), 'M2(z,A,A)': lambda A, z: M(2, z, A, A),
    'M3(A,z,A)': lambda A, z: M(3, A, z, A), 'M3(A,z,z)': lambda A, z: M(3, A, z, z),
    'M3(z,A,A)': lambda A, z: M(3, z, A, A),
}


class EGraphCat(EGraphLemma):
    """as search2.EGraphCat: every pair (r1, r2) of one-step residuals, every split (mask from 0)"""
    def __init__(self, n, max_gen, lem_gen, max_nodes, explain=False, exact=True):
        super().__init__(n, max_gen, lem_gen, max_nodes, explain, exact)
        tp = {k: template(v) for k, v in CAT_R.items()}
        self._pairs = [(r1, r2, tp[r1], tp[r2]) for r1 in CAT_R for r2 in CAT_R if not (r1 == 'A' and r2 == 'A')]

    def lemma_instances(self, T):
        body = _T[T][1]
        k = occ_count(body, 0)
        if k == 0 or k > 3:
            return []
        out = []
        for mask in range(0, 2 ** k):
            for n1, n2, t1, t2 in self._pairs:
                reps = tuple(t2 if mask >> j & 1 else t1 for j in range(k))
                out.append((mk((TMU, occ_replace(body, 0, T, reps, [0]))), (n1, n2, mask)))
        return out


# =============================================================== search_n4_lemmas.run
def n4_seed_ids(eg, n):
    x = eg.insert(X)
    om = eg.insert(OMEGA)
    a = {i: eg.insert(mu(M(i, X, b(0), b(0)))) for i in range(1, n + 1)}
    c = {i: eg.insert(mu(M(i, X, X, b(0)))) for i in range(1, n + 1)}
    for i in range(1, n + 1):
        eg.insert(mu(mu(M(i, X, b(1), b(0)))))
        eg.insert(mu(M(i, X, b(0), X)))
        eg.insert(mu(M(i, b(0), b(0), X)))
        eg.insert(mu(M(i, b(0), X, X)))
    return x, om, a, c


def run_n4_lemmas(n, max_gen, lem_gen, cap, schemes, extra_seeds=(), max_rounds=40, progress=None,
                  explain=False, return_graph=False, exact=True):
    """same seeds, targets and stop rule as search_n4_lemmas.run; progress(eg, round, res) is called
    after every round."""
    import time
    eg = EGraphL(n, max_gen, lem_gen, cap, schemes, explain=explain, exact=exact)
    x, om, a, c = n4_seed_ids(eg, n)
    for s in extra_seeds:
        eg.insert(s)

    def targets(g):
        res = {f'a{i}=x': g.eq(a[i], x) for i in range(2, n + 1)}
        res['collapse'] = g.eq(x, om)
        return res

    t = time.time()
    rnd = [0]

    def stop(g):
        rnd[0] += 1
        if progress is not None:
            progress(g, rnd[0], targets(g))
        return g.eq(x, om)

    r = eg.saturate(max_rounds=max_rounds, stop=stop)
    out = (r, len(eg.hc), time.time() - t, targets(eg))
    if return_graph:
        return out + (eg, (x, om, a, c))
    return out
