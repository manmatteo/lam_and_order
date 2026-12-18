"""Exact SAT test on the two-valued cube {s,t}^(k+1) of a finite HM_n model (necessary conditions, all depths):
unknown values T_c(x) in A for every component c and x in {s,t}^(k+1);
  - link identities and endpoints at cube points,
  - for every reflexive compatible relation rho of A: T_c(x) rho T_c(y) whenever x rho y coordinatewise.
UNSAT  => the topology is impossible in HM_n.
usage: python3 cube_sat.py MODEL n k TYPES ORDER   e.g.  hm4_model_opus.txt 4 8 UEUEUEU 0,4,2,6,3,5,1"""
import itertools, subprocess, sys, os, time
from pinned_subalg import load_model
from rcount_paths import path_links
from model_csp import relations


def build(model, n, k, links, cnf_path):
    size, M, R, s, t = model
    P = 1 << (k + 1)                       # cube points: bit j = 1 means t at axis j (axes a1..ak, w)
    var = lambda c, x, a: 1 + (c * P + x) * size + a
    nv = k * P * size
    clauses = []
    pt = lambda x: tuple(t if (x >> j) & 1 else s for j in range(k + 1))
    for c in range(k):
        for x in range(P):
            clauses.append([var(c, x, a) for a in range(size)])
            for a, b in itertools.combinations(range(size), 2):
                clauses.append([-var(c, x, a), -var(c, x, b)])
    def eq(c1, x1, c2, x2):
        for a in range(size):
            clauses.append([-var(c1, x1, a), var(c2, x2, a)])
            clauses.append([var(c1, x1, a), -var(c2, x2, a)])
    allone = (1 << k) - 1
    for a in (0, allone):
        for u in (0, 1):
            x = a | (u << k)
            uval = t if u else s
            clauses.append([var(0, x, uval)])
            clauses.append([var(k - 1, x, uval)])
    for typ, p, q, blocks in links:
        for vals in itertools.product((0, 1), repeat=len(blocks)):
            x = 0
            for bl, v in zip(blocks, vals):
                if v:
                    for j in bl:
                        x |= 1 << j
            if typ == 'U':
                eq(p, x | (((x >> p) & 1) << k), q, x | (((x >> q) & 1) << k))
            else:
                for w in (0, 1):
                    eq(p, x | (w << k), q, x | (w << k))
    rels = relations(model, n)
    used = lambda c, a: nv + 1 + c * size + a
    nv2 = nv + k * size
    for rho in rels:
        st = (s, t) in rho
        ts = (t, s) in rho
        forb = [(a, b) for a in range(size) for b in range(size) if (a, b) not in rho]
        if st and ts:
            # all cube values of a component pairwise rho-related: clique over used values
            for c in range(k):
                for a, b in forb:
                    clauses.append([-used(c, a), -used(c, b)])
            continue
        if not st and not ts:
            continue
        # comparable pairs x <= y (st) or y <= x (ts): x subset y as bitmasks
        for x in range(P):
            sub = x
            # iterate supersets y of x
            comp = ((P - 1) ^ x)
            y_extra = comp
            while True:
                y = x | y_extra
                if y != x:
                    lo, hi = (x, y) if st else (y, x)
                    for c in range(k):
                        for a, b in forb:
                            clauses.append([-var(c, lo, a), -var(c, hi, b)])
                if y_extra == 0:
                    break
                y_extra = (y_extra - 1) & comp
    for c in range(k):
        for x in range(P):
            for a in range(size):
                clauses.append([-var(c, x, a), used(c, a)])
    with open(cnf_path, 'w') as fh:
        fh.write(f"p cnf {nv2} {len(clauses)}\n")
        for cl in clauses:
            fh.write(' '.join(map(str, cl)) + ' 0\n')
    return nv, P, len(clauses), len(rels)


if __name__ == '__main__':
    mf, n, k, types, order = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], tuple(int(z) for z in sys.argv[5].split(','))
    model = load_model(mf, n=n)
    links = path_links(k, types, order)
    cnf = f'/tmp/cube_{os.getpid()}.cnf' if len(sys.argv) < 7 else sys.argv[6]
    t0 = time.time()
    nv, P, ncl, nr = build(model, n, k, links, cnf)
    print(f"{mf}: |A|={model[0]}, k={k}, {types} order {order}: {k*P} cells, {ncl} clauses, {nr} relations ({time.time()-t0:.0f}s)", flush=True)
    out = subprocess.run(['kissat', '-q', cnf], capture_output=True, text=True)
    status = [l for l in out.stdout.splitlines() if l.startswith('s ')]
    print("  SAT solver:", status[0] if status else out.stdout[-300:], f"({time.time()-t0:.0f}s)")
