"""CEGAR on the two-valued cube: binary-relation SAT (cube_sat.py) + lazily added ternary term constraints.
For a triple of cube points (x, y, z), every term function T satisfies
    (T(x), T(y), T(z)) in Sg_{A^3}( {(x_j, y_j, z_j) : j = axis} )        (columns over {s,t}^3).
Loop: solve; sample triples; for violated ones add the full ternary constraint (all components); repeat.
UNSAT => topology impossible in HM_n (all depths). Writes the final table if no violation is found."""
import itertools, subprocess, sys, time, pickle, os
import numpy as np
from pinned_subalg import load_model
from rcount_paths import path_links
import cube_sat


def sgN(model, n, cols):
    return sg3(model, n, cols)


def sg3(model, n, cols):
    size, M = model[0], model[1]
    S = set(cols)
    fr = list(S)
    while fr:
        L = list(S); new = []
        for i in range(1, n + 1):
            op = M[i]
            for x in L:
                for y in L:
                    for z in L:
                        v = tuple(op[x[q]][y[q]][z[q]] for q in range(len(x)))
                        if v not in S:
                            S.add(v); new.append(v)
        fr = new
    return S


def main():
    mf, n, k, types, order = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], tuple(int(z) for z in sys.argv[5].split(','))
    rounds = int(sys.argv[6]) if len(sys.argv) > 6 else 30
    model = load_model(mf, n=n)
    size, M, R, s, t = model
    links = path_links(k, types, order)
    work = os.environ.get('CUBE_DIR', '/tmp')
    base = os.path.join(work, 'cube_base.cnf')
    nv, P, ncl, nr = cube_sat.build(model, n, k, links, base)
    with open(base) as fh:
        header = fh.readline()
        body = fh.read()
    nvars = int(header.split()[2])
    var = lambda c, x, a: 1 + (c * P + x) * size + a
    # membership table for all 256 column-type masks
    member = np.zeros((256, size, size, size), dtype=bool)
    for mask in range(256):
        cols = [tuple(t if (ty >> b) & 1 else s for b in range(3)) for ty in range(8) if (mask >> ty) & 1]
        if not cols:
            continue
        for v in sg3(model, n, cols):
            member[mask][v] = True
    print(f"base: {k*P} cells, {ncl} clauses; ternary Sg tables ready", flush=True)
    extra = []
    added = set()
    store = os.path.join(work, 'cube_added_%s_%d.pkl' % (os.path.basename(mf), k))
    saved = pickle.load(open(store, 'rb')) if os.path.exists(store) else []
    rng = np.random.default_rng(len(saved))
    sg4cache = {}

    def add_constraint(pts, m, arity):
        if arity == 3:
            forb = [(a, b, cc) for a in range(size) for b in range(size) for cc in range(size) if not member[m, a, b, cc]]
        else:
            ok = sg4(m)
            forb = [v for v in itertools.product(range(size), repeat=4) if v not in ok]
        for c in range(k):
            for v in forb:
                extra.append([-var(c, q, a) for q, a in zip(pts, v)])

    def sg4(m):
        if m not in sg4cache:
            cols = [tuple(t if (ty >> b) & 1 else s for b in range(4)) for ty in range(16) if (m >> ty) & 1]
            sg4cache[m] = sgN(model, n, cols)
        return sg4cache[m]
    for pts, m in saved:
        added.add(pts); add_constraint(pts, m, len(pts))
    print(f"resumed {len(saved)} stored constraints", flush=True)
    cnf = os.path.join(work, 'cube_cur.cnf')
    for rd in range(rounds):
        with open(cnf, 'w') as fh:
            fh.write(f"p cnf {nvars} {ncl + len(extra)}\n")
            fh.write(body)
            for cl in extra:
                fh.write(' '.join(map(str, cl)) + ' 0\n')
        out = subprocess.run(['kissat', '-q', cnf], capture_output=True, text=True).stdout
        if 's UNSATISFIABLE' in out:
            print(f"round {rd}: UNSATISFIABLE with {len(added)} ternary point-triples -> TOPOLOGY IMPOSSIBLE (all depths)", flush=True)
            pickle.dump(sorted(added), open(os.path.join(work, 'cube_unsat_triples.pkl'), 'wb'))
            return
        vals = set()
        for line in out.splitlines():
            if line.startswith('v '):
                vals.update(int(z) for z in line.split()[1:] if int(z) > 0)
        T = np.zeros((k, P), dtype=np.int64)
        for c in range(k):
            for x in range(P):
                for a in range(size):
                    if var(c, x, a) in vals:
                        T[c, x] = a
        # sample triples
        Nsamp = 400000
        X = rng.integers(0, P, Nsamp); Y = rng.integers(0, P, Nsamp); Z = rng.integers(0, P, Nsamp)
        mask = np.zeros(Nsamp, dtype=np.int64)
        for j in range(k + 1):
            ty = ((X >> j) & 1) | (((Y >> j) & 1) << 1) | (((Z >> j) & 1) << 2)
            mask |= 1 << ty
        newtri = []
        for c in range(k):
            bad = ~member[mask, T[c, X], T[c, Y], T[c, Z]]
            for idx in np.nonzero(bad)[0][:300]:
                tri = (int(X[idx]), int(Y[idx]), int(Z[idx]))
                if tri not in added:
                    added.add(tri); newtri.append((tri, int(mask[idx])))
        if not newtri:
            # exhaustive ternary check
            for c in range(k):
                for x in range(P):
                    Y, Z = np.meshgrid(np.arange(P), np.arange(P), indexing='ij')
                    Y = Y.ravel(); Z = Z.ravel()
                    mk = np.zeros(len(Y), dtype=np.int64)
                    for j in range(k + 1):
                        mk |= 1 << (((x >> j) & 1) | (((Y >> j) & 1) << 1) | (((Z >> j) & 1) << 2))
                    bad = ~member[mk, T[c, x], T[c, Y], T[c, Z]]
                    for idx in np.nonzero(bad)[0][:50]:
                        tri = (x, int(Y[idx]), int(Z[idx]))
                        if tri not in added:
                            added.add(tri); newtri.append((tri, int(mk[idx])))
                    if len(newtri) > 300:
                        break
                if len(newtri) > 300:
                    break
            print(f"round {rd}: exhaustive ternary check -> {len(newtri)} violations", flush=True)
            if not newtri:
                pickle.dump(T, open(os.path.join(work, 'cube_table.pkl'), 'wb'))
                print("TERNARY-CLEAN table saved (cube_table.pkl)", flush=True)
                if os.environ.get('SKIP4'):
                    return
        new4 = []
        if not newtri:
            # sample 4-point constraints
            N4 = 200000
            Q = rng.integers(0, P, (4, N4))
            mk = np.zeros(N4, dtype=np.int64)
            for j in range(k + 1):
                ty = sum((((Q[b] >> j) & 1) << b) for b in range(4))
                mk |= 1 << ty
            for c in range(k):
                vals4 = T[c, Q]
                for idx in range(N4):
                    m = int(mk[idx])
                    if tuple(int(v) for v in vals4[:, idx]) not in sg4(m):
                        pts = tuple(int(q) for q in Q[:, idx])
                        if pts not in added:
                            added.add(pts); new4.append((pts, m))
                    if len(new4) > 100:
                        break
                if len(new4) > 100:
                    break
            print(f"round {rd}: 4-point sample -> {len(new4)} violations", flush=True)
        print(f"round {rd}: SAT; new constraints {len(newtri)} ternary + {len(new4)} quaternary (total {len(added)})", flush=True)
        for pts, m in newtri + new4:
            add_constraint(pts, m, len(pts))
        saved.extend(newtri + new4)
        pickle.dump(saved, open(store, 'wb'))
        if not newtri and not new4:
            pickle.dump(T, open(os.path.join(work, 'cube_table.pkl'), 'wb'))
            print("NO violation (exhaustive ternary, sampled quaternary): table saved", flush=True)
            return
    print("round limit reached")


if __name__ == '__main__':
    main()
