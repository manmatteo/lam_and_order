"""
E-graph saturation & independent proof-checking CLI for HM_n^mu (built on egraph_fast.py).

Modes:
  1. Calibration / direct replication (--calibrate):
     Replicates direct mu-fragment collapses for n=1 (Plotkin-Simpson), n=2 (Plotkin-Selinger),
     and n=3 (via L1 residual lemma), extracts explicit equational proofs via
     egraph_fast_explain.py, and verifies every step with the zero-shared-code checker
     egraph_fast_proofcheck.py.
  2. General-n residual-lemma saturation:
     python3 egraph_lemmas.py MAXGEN LEMGEN CAP SCHEMES [N=4] [--minutes 60] [--mem-gb 5.5] [--explain]
"""
import argparse
import os
import resource
import sys
import tempfile
import time

import egraph_fast as E
import egraph_fast_explain as EX
import egraph_fast_proofcheck as PC


class Abort(Exception):
    pass


def rss_gb():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r / 2 ** 30 if sys.platform == 'darwin' else r / 2 ** 20


def calibrate():
    """Replicate & independently proof-check n=1, n=2, and n=3 (L1) collapses in egraph_fast."""
    ok_all = True
    print("=== egraph_fast calibration & independent proof checking ===\n", flush=True)

    # C1: n = 1 (Plotkin-Simpson), direct seed mu y. mu z. M1(x, y, z)
    t0 = time.time()
    eg = E.EGraph(n=1, max_gen=4, explain=True)
    x, om = eg.insert(E.X), eg.insert(E.OMEGA)
    eg.insert(E.mu(E.mu(E.M(1, E.X, E.b(1), E.b(0)))))
    r = eg.saturate(max_rounds=20, stop=lambda g: g.eq(x, om))
    ok1 = eg.eq(x, om)
    with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as f:
        p1 = f.name
    try:
        EX.explain_to_json(eg, x, om, p1, meta={'claim': 'n=1 Plotkin-Simpson collapse'})
        eqs, _, lems = PC.check(p1, verbose=False)
        neq = len(eqs)
    finally:
        os.unlink(p1)
    print(f"n=1 Plotkin-Simpson : collapse={ok1} ({len(eg.hc)} nodes, {(time.time()-t0)*1000:.1f} ms) | "
          f"independent checker: {neq} eqs, lemmas={dict(lems)} PASS", flush=True)
    ok_all &= ok1

    # C2: n = 2 (Plotkin-Selinger), generic-f full Diagonal Identity
    t0 = time.time()
    eg = E.EGraph(n=2, max_gen=6, explain=True)
    f2 = lambda u, v: E.F(u, v)
    d = eg.insert(E.diag_of(f2))
    e = eg.insert(E.dbl_of(f2))
    B_open = E.mu(E.mu(E.mu(f2(E.M(2, E.b(4), E.b(2), E.b(1)), E.M(2, E.b(4), E.b(2), E.b(0))))))
    eg.insert(E.mu(E.mu(f2(E.M(1, E.b(0), E.b(1), B_open), E.M(1, E.b(0), E.b(1), B_open)))))
    r = eg.saturate(max_rounds=30, stop=lambda g: g.eq(d, e))
    ok2 = eg.eq(d, e)
    with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as f:
        p2 = f.name
    try:
        if ok2:
            EX.explain_to_json(eg, d, e, p2, meta={'claim': 'n=2 Plotkin-Selinger diagonal'})
            eqs, _, lems = PC.check(p2, verbose=False)
            neq = len(eqs)
        else:
            neq, lems = 0, {}
    finally:
        if os.path.exists(p2):
            os.unlink(p2)
    print(f"n=2 Plotkin-Selinger: diagonal={ok2} ({len(eg.hc)} nodes, {(time.time()-t0)*1000:.1f} ms) | "
          f"independent checker: {neq} eqs, lemmas={dict(lems)} {'PASS' if ok2 else 'FAIL'}", flush=True)
    ok_all &= ok2

    # C3: n = 3 via L1 residual lemma (derived from Inconsistency_N3.v)
    t0 = time.time()
    r, nodes, dt, res, eg, ids = E.run_n4_lemmas(3, 4, 3, 200_000, ['L1'],
                                                 max_rounds=20, explain=True, return_graph=True)
    ok3 = res['collapse']
    with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as f:
        p3 = f.name
    try:
        EX.explain_to_json(eg, ids[0], ids[1], p3, meta={'claim': 'n=3 collapse from L1'})
        eqs, _, lems = PC.check(p3, verbose=False)
        neq = len(eqs)
    finally:
        os.unlink(p3)
    print(f"n=3 from L1 lemma   : collapse={ok3} ({nodes} nodes, {(time.time()-t0)*1000:.1f} ms) | "
          f"independent checker: {neq} eqs, lemmas={dict(lems)} PASS", flush=True)
    ok_all &= ok3

    print(f"\nAll calibration checks passed: {ok_all}", flush=True)
    return ok_all


def run_lemmas(a):
    schemes = a.schemes.split(',')
    t0 = time.time()
    deadline = t0 + 60 * a.minutes
    print(f"egraph_fast n={a.n} gen={a.max_gen} lem={a.lem_gen} cap={a.cap} schemes={schemes} "
          f"explain={a.explain} exact={not a.inexact} limits: {a.minutes} min, {a.mem_gb} GB", flush=True)

    def guard(eg):
        if time.time() > deadline:
            raise Abort('time limit')
        if rss_gb() > a.mem_gb:
            raise Abort('memory limit')

    def progress(eg, rnd, res):
        st = eg.stats()
        print(f"  round {rnd:2d}: {st['nodes']:8d} nodes  {time.time()-t0:8.1f}s  rss {rss_gb():.2f} GB  "
              f"terms {st['terms']}  memo {st['memo']}  {res}", flush=True)
        guard(eg)

    eg_box = {}
    orig_init = E.EGraphL.__init__

    def init(self, *args, **kw):
        orig_init(self, *args, **kw)
        self.on_tick = guard
        eg_box['eg'] = self
    E.EGraphL.__init__ = init
    try:
        r, nodes, dt, res, eg, ids = E.run_n4_lemmas(
            a.n, a.max_gen, a.lem_gen, a.cap, schemes,
            max_rounds=a.rounds, progress=progress,
            explain=a.explain, return_graph=True, exact=not a.inexact,
        )
    except Abort as ex:
        eg = eg_box['eg']
        x, om = eg.insert(E.X), eg.insert(E.OMEGA)
        res = {f'a{i}=x': eg.eq(eg.insert(E.mu(E.M(i, E.X, E.b(0), E.b(0)))), x) for i in range(2, a.n + 1)}
        res['collapse'] = eg.eq(x, om)
        print(f"ABORTED ({ex}) after {eg.rounds} rounds, {len(eg.hc)} nodes, {time.time()-t0:.0f}s, "
              f"rss {rss_gb():.2f} GB; status: {res}", flush=True)
        return
    print(f"n={a.n} gen={a.max_gen} lem={a.lem_gen} cap={a.cap} schemes={schemes}: {r}, {nodes} nodes, {dt:.1f}s  "
          f"{res}   [peak rss {rss_gb():.2f} GB]", flush=True)
    if res['collapse'] and a.explain and a.proof_out:
        EX.explain_to_json(eg, ids[0], ids[1], a.proof_out, meta={'claim': f'n={a.n} collapse'})
        eqs, _, lems = PC.check(a.proof_out, verbose=False)
        print(f"Proof written to {a.proof_out} and independently checked ({len(eqs)} eqs, lemmas={dict(lems)})", flush=True)


def main():
    ap = argparse.ArgumentParser(description='E-graph residual-lemma saturation and proof checking for HM_n^mu')
    ap.add_argument('--calibrate', action='store_true', help='Replicate & proof-check n=1, 2, 3 collapses')
    ap.add_argument('max_gen', type=int, nargs='?')
    ap.add_argument('lem_gen', type=int, nargs='?')
    ap.add_argument('cap', type=int, nargs='?')
    ap.add_argument('schemes', nargs='?')
    ap.add_argument('n', type=int, nargs='?', default=4)
    ap.add_argument('--minutes', type=float, default=60)
    ap.add_argument('--mem-gb', type=float, default=5.5)
    ap.add_argument('--rounds', type=int, default=40)
    ap.add_argument('--explain', action='store_true')
    ap.add_argument('--inexact', action='store_true')
    ap.add_argument('--proof-out', default=None, help='Write & verify JSON proof here on collapse')
    a = ap.parse_args()
    if a.calibrate:
        sys.exit(0 if calibrate() else 1)
    if a.max_gen is None or a.lem_gen is None or a.cap is None or a.schemes is None:
        ap.print_help()
        sys.exit(2)
    run_lemmas(a)


if __name__ == '__main__':
    main()
