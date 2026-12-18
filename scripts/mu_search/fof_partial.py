"""
First-order 'partial model' encoding of a finite fragment of HM_n^mu into TPTP FOF,
with a built-in Vampire runner for two-sided testing (refutation vs. finite partial model).

Given a finite set S of mu-terms (de Bruijn, as in egraph_fast.py), produces a TPTP FOF problem:
  * the HM_n chain identities on m1..mn;
  * for every mu-subterm j of S, a function symbol mu_j of its free variables, with
      FOLD:  mu_j(V) = body_j[mu_j(V) / z, V]
  * for every pair (j, k) of mu-subterms (including j = k), EXT-COHERENCE:
      mu_j(V) != mu_k(W)  =>  ?[Z]. body_j[Z, V] != body_k[Z, W]
    (contrapositive of mu-congruence: equal functions have equal selected fixpoints);
  * for each parameter p, p != mu z. z.

Soundness: if lambda-beta + HM_n is consistent, its open term model satisfies all axioms,
so a REFUTATION proves inconsistency of lambda-beta + HM_n, while a FINITE MODEL proves
that no derivation confined to S-instances can collapse the theory.

Usage:
  python3 fof_partial.py --calibrate [SECONDS]
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile

from egraph_fast import free_idx, OMEGA, M, mu, b, X


def mu_subterms(t, acc):
    tag = t[0]
    if tag == 'mu':
        acc.setdefault(t, len(acc))
        mu_subterms(t[1], acc)
    elif tag == 'M':
        for s in t[2:]:
            mu_subterms(s, acc)
    elif tag == 'f':
        for s in t[1:]:
            mu_subterms(s, acc)
    return acc


class Enc:
    def __init__(self, terms, n):
        self.n = n
        self.mus = {}
        for t in list(terms) + [OMEGA]:
            mu_subterms(t, self.mus)
        self.params = set()
        for t in terms:
            self._params(t)

    def _params(self, t):
        if t[0] == 'p':
            self.params.add(t[1])
        elif t[0] == 'mu':
            self._params(t[1])
        elif t[0] == 'M':
            for s in t[2:]:
                self._params(s)
        elif t[0] == 'f':
            for s in t[1:]:
                self._params(s)

    def fv(self, t):
        return sorted(free_idx(t))

    def tr(self, t, ctx):
        tag = t[0]
        if tag == 'p':
            return 'p_' + t[1]
        if tag == 'b':
            return ctx[t[1]]
        if tag == 'M':
            return f"m{t[1]}({self.tr(t[2], ctx)},{self.tr(t[3], ctx)},{self.tr(t[4], ctx)})"
        if tag == 'f':
            return f"ff({self.tr(t[1], ctx)},{self.tr(t[2], ctx)})"
        if tag == 'mu':
            j = self.mus[t]
            args = [ctx[i] for i in self.fv(t)]
            return f"mu{j}({','.join(args)})" if args else f"mu{j}"
        raise ValueError(t)

    def head(self, t, V):
        j = self.mus[t]
        return f"mu{j}({','.join(V)})" if V else f"mu{j}"

    def problem(self, extra_axioms=(), target=None):
        out = []
        n = self.n
        out.append("fof(sel, axiom, ![X,Y]: m1(X,Y,Y) = X).")
        for i in range(1, n):
            out.append(f"fof(step{i}, axiom, ![X,Y]: m{i}(X,X,Y) = m{i+1}(X,Y,Y)).")
        out.append(f"fof(last, axiom, ![X,Y]: m{n}(X,X,Y) = Y).")
        items = sorted(self.mus.items(), key=lambda kv: kv[1])
        for t, j in items:
            fv = self.fv(t)
            V = [f"V{i}" for i in fv]
            maxi = max(fv) + 1 if fv else 0
            ctx_fold = [self.head(t, V)] + [f"V{i}" for i in range(maxi)]
            q = f"![{','.join(V)}]: " if V else ""
            out.append(f"fof(fold{j}, axiom, {q}{self.head(t, V)} = {self.tr(t[1], ctx_fold)}).")
        for t1, j in items:
            for t2, k in items:
                if k < j:
                    continue
                fv1, fv2 = self.fv(t1), self.fv(t2)
                V = [f"V{i}" for i in fv1]
                W = [f"W{i}" for i in fv2]
                c1 = ["Z"] + [f"V{i}" for i in range(max(fv1) + 1 if fv1 else 0)]
                c2 = ["Z"] + [f"W{i}" for i in range(max(fv2) + 1 if fv2 else 0)]
                b1, b2 = self.tr(t1[1], c1), self.tr(t2[1], c2)
                if j == k and not fv1:
                    continue
                qs = V + W
                q = f"![{','.join(qs)}]: " if qs else ""
                out.append(f"fof(ext{j}_{k}, axiom, {q}({self.head(t1, V)} != {self.head(t2, W)} "
                           f"=> ?[Z]: {b1} != {b2})).")
        om = self.head(OMEGA, [])
        for a in extra_axioms:
            out.append(a)
        if target is None:
            for p in sorted(self.params):
                out.append(f"fof(nontriv_{p}, axiom, p_{p} != {om}).")
        else:
            out.append(target)
        return "\n".join(out) + "\n"


def run_vampire(prob, secs=15, fmb=False):
    with tempfile.NamedTemporaryFile('w', suffix='.p', delete=False) as f:
        f.write(prob)
        name = f.name
    args = ['vampire', '-t', str(secs)] + (['--saturation_algorithm', 'fmb'] if fmb else ['--mode', 'casc'])
    try:
        out = subprocess.run(args + [name], capture_output=True, text=True, timeout=secs + 20).stdout
    except subprocess.TimeoutExpired:
        out = 'Termination reason: Timeout'
    finally:
        if os.path.exists(name):
            os.unlink(name)
    st = [l for l in out.splitlines() if 'SZS status' in l or 'Termination reason' in l]
    return (st[-1].strip() if st else out[-200:]), out


def check_fragment(name, terms, n, secs=15):
    e = Enc(terms, n)
    prob = e.problem()
    ref, _ = run_vampire(prob, secs, fmb=False)
    mod, out = run_vampire(prob, secs, fmb=True)
    msize = ''
    if 'Satisfiable' in mod:
        sz = re.findall(r"fmb_\$i_(\d+)", out)
        msize = f" (size {max(map(int, sz))})" if sz else ''
    print(f"{name:54s} mu={len(e.mus):2d} | prove: {ref:35s} | fmb: {mod}{msize}", flush=True)
    return prob


def main():
    ap = argparse.ArgumentParser(description='Vampire FOF partial-model checker for HM_n^mu')
    ap.add_argument('--calibrate', action='store_true', help='Run n=1 and n=2 calibration checks with Vampire')
    ap.add_argument('-t', '--secs', type=int, default=10, help='Per-query Vampire timeout in seconds')
    a = ap.parse_args()
    if a.calibrate:
        dblM = lambda i: mu(mu(M(i, X, b(1), b(0))))
        f2 = lambda u, v: M(2, X, u, v)
        Bt = mu(mu(mu(f2(M(2, b(4), b(2), b(1)), M(2, b(4), b(2), b(0))))))
        ps_seed = mu(mu(f2(M(1, b(0), b(1), Bt), M(1, b(0), b(1), Bt))))
        check_fragment("CAL n=1  S={dbl(M1 x)}  (expect Unsatisfiable)", [dblM(1)], 1, a.secs)
        check_fragment("CAL n=2  S={PS(M2 x), dbl M1, M2} (expect Unsat)", [ps_seed, dblM(1), dblM(2)], 2, a.secs)
        check_fragment("CAL n=2  S={dbl M1, M2} only (expect Finite Model)", [dblM(1), dblM(2)], 2, a.secs)
    else:
        ap.print_help()


if __name__ == '__main__':
    main()
