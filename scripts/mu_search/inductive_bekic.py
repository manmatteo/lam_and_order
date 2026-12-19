#!/usr/bin/env python3
"""
Explicit inductive doubling constructor of 2^(n-1)-component balanced hybrid
Bekic witnesses proving Residual-Free Diagonal (id in D) and inconsistency of
order-n Hagemann-Mitschke chains ((n+1)-permutability / T_{n+1}) for ALL n >= 1.

Base cases:
  n = 1 (k = 1, m = 0): W = [w]
  n = 2 (k = 2, m = 1): W = [M1(w, a1, a2), M2(a1, a2, w)]

Inductive doubling step (n-1, k, m) -> (n, 2k, 2m) for n >= 3:
  Let d = a_{2k}, sigma(x) = M2(x, d, d), tau(x) = sigma^m(x).
  - Left half A_1..A_k:
      substitute x |-> tau(x) into W^{(n-1)}, replacing the single w in A_1 by
      H_m(w, a_1, d) where H_0(w,a1,d)=w, H_{r+1}(w,a1,d)=M1(H_r, sigma^r(a1), d).
  - Right half A_{k+1}..A_{2k}:
      shift all operators of W^{(n-1)} up by +1 (M_i -> M_{i+1}) on a_{k+1}..a_{2k}
      giving S_1..S_k with S_1(E) = tau(w), and wrap S_j in m layers of
      M_n(tau(a_1), phi_{n-1}^{r-1}(tau(a_1), Y_j), T^{(r-1)}_j)
      where Y_1 = sigma^{m-1}(M2(w, a_{k+1}, a_{k+2})) and
            Y_{2..k} = sigma^{m-1}(M3(a_{k+1}, a_{k+2}, a_{k+2})).

This is the exact finite-term counterpart of the all-n formal proof in
theories/Inconsistency_AllN.v.

Usage:
  python3 scripts/mu_search/inductive_bekic.py --check 2 3 4 5 6 7 8 9 10
  python3 scripts/mu_search/inductive_bekic.py --n 4 --rocq /tmp/hm4_ind.v
"""
import argparse
import os
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from termstore import TermStore
import gen_rocq
import mitm_bekic as mb


def subst_term(t, env):
    if isinstance(t, str):
        return env.get(t, t)
    return (t[0], subst_term(t[1], env), subst_term(t[2], env), subst_term(t[3], env))


def shift_ops(t, delta):
    if isinstance(t, str):
        return t
    return (t[0] + delta, shift_ops(t[1], delta), shift_ops(t[2], delta), shift_ops(t[3], delta))


def sigma_pow(m, x, d):
    t = x
    for _ in range(m):
        t = (2, t, d, d)
    return t


def head_bridge(m, w, a1, d):
    if m == 0:
        return w
    return (1, head_bridge(m - 1, w, a1, d), sigma_pow(m - 1, a1, d), d)


def phi_pow(n, r, c, x):
    t = x
    for _ in range(r):
        t = (n, c, t, t)
    return t


def balanced_links(k):
    """Derivation-ordered (typ, p, q) links for balanced binary tree of size k = 2^d."""
    links = [('U', j + 1, j + 2) for j in range(0, k, 2)]
    step = 2
    while step < k:
        for base in range(0, k, 2 * step):
            links.append(('E', base + step, base + step + 1))
        step *= 2
    return links


def build_witness(n):
    """Return tuple-AST (slot1, slot2, links, m) for order-n HM ((n+1)-permutability)."""
    if n < 1:
        raise ValueError("n must be >= 1")
    if n == 1:
        return ['w'], ['w'], [], 0
    if n == 2:
        slot2 = [(1, 'w', 'a1', 'a2'), (2, 'a1', 'a2', 'w')]
        return mb.canonical_slot1(2, 2), slot2, [('U', 1, 2)], 1

    _, W_prev, _, m = build_witness(n - 1)
    k = len(W_prev)
    d = f'a{2 * k}'

    env_L = {f'a{i}': sigma_pow(m, f'a{i}', d) for i in range(1, k + 1)}
    env_L['w'] = sigma_pow(m, 'w', d)
    env_L1 = dict(env_L)
    env_L1['w'] = head_bridge(m, 'w', 'a1', d)
    left = [subst_term(W_prev[0], env_L1)] + [subst_term(W_prev[i], env_L) for i in range(1, k)]

    env_R = {f'a{i}': f'a{k + i}' for i in range(1, k + 1)}
    env_R['w'] = 'w'
    S = [shift_ops(subst_term(t, env_R), 1) for t in W_prev]

    ak1, ak2 = f'a{k + 1}', f'a{k + 2}'
    Y1 = sigma_pow(m - 1, (2, 'w', ak1, ak2), d)
    Yrest = sigma_pow(m - 1, (3, ak1, ak2, ak2), d)
    Ys = [Y1] + [Yrest] * (k - 1)

    tau_a1 = sigma_pow(m, 'a1', d)
    right = []
    for j in range(k):
        T = S[j]
        for r in range(1, m + 1):
            Yr = phi_pow(n, r - 1, tau_a1, Ys[j])
            T = (n, tau_a1, Yr, T)
        right.append(T)

    slot2 = left + right
    slot1 = mb.canonical_slot1(n, 2 * k)
    links = balanced_links(2 * k)
    return slot1, slot2, links, 2 * m


def build_witness_dag(ts, n, op_base=1, var_ids=None, w1_id=0, w_id=0):
    """Build hash-consed DAG witness directly in TermStore ts (O(k * m) nodes, zero tree blowup)."""
    if var_ids is None:
        var_ids = list(range(1, (1 << (n - 1)) + 1))
    if n == 1:
        return [w1_id], 0
    if n == 2:
        a1, a2 = var_ids
        return [ts.mk(op_base, w1_id, a1, a2), ts.mk(op_base + 1, a1, a2, w_id)], 1

    k = len(var_ids) // 2
    m = 1 << (n - 3)
    vL, vR = var_ids[:k], var_ids[k:]
    a1, d = vL[0], vR[-1]

    def sig_p(r, x):
        t = x
        for _ in range(r):
            t = ts.mk(op_base + 1, t, d, d)
        return t

    def H_p(r, w_arg):
        t = w_arg
        for j in range(r):
            t = ts.mk(op_base, t, sig_p(j, a1), d)
        return t

    vL_sig = [sig_p(m, x) for x in vL]
    left, _ = build_witness_dag(ts, n - 1, op_base, vL_sig, H_p(m, w1_id), sig_p(m, w_id))
    S, _ = build_witness_dag(ts, n - 1, op_base + 1, vR, w_id, w_id)

    ak1, ak2 = vR[0], vR[1]
    Y1 = sig_p(m - 1, ts.mk(op_base + 1, w_id, ak1, ak2))
    Yrest = sig_p(m - 1, ts.mk(op_base + 2, ak1, ak2, ak2))
    tau_a1 = sig_p(m, a1)
    op_last = op_base + n - 1

    # Precompute phi_pow(op_last, r, tau_a1, Y1 / Yrest) for r = 0..m-1
    Y1_p = [Y1]
    Yr_p = [Yrest]
    for _ in range(m - 1):
        Y1_p.append(ts.mk(op_last, tau_a1, Y1_p[-1], Y1_p[-1]))
        Yr_p.append(ts.mk(op_last, tau_a1, Yr_p[-1], Yr_p[-1]))

    right = []
    for j in range(k):
        T = S[j]
        Yseq = Y1_p if j == 0 else Yr_p
        for r in range(m):
            T = ts.mk(op_last, tau_a1, Yseq[r], T)
        right.append(T)
    return left + right, 2 * m


def verify_dag(n, hm_order=None):
    """Build and verify the 2^(n-1)-component witness in free HM_{hm_order} using DAG sharing."""
    if hm_order is None:
        hm_order = n
    k = 1 << (n - 1)
    ts = TermStore(hm_order, k + 1, cap_log=22)
    ids, m = build_witness_dag(ts, n)

    def sub(tid, repl):
        vm = list(range(k + 1))
        for a, b in repl.items():
            vm[a] = b
        return int(ts.subst([tid], vm)[0])

    alleq = {i: 1 for i in range(1, k + 1)}
    ok_a1 = (sub(ids[0], alleq) == 0)
    ok_ak = (sub(ids[-1], alleq) == 0)

    ok_links = True
    for j in range(0, k, 2):
        if sub(ids[j], {0: j + 1}) != sub(ids[j + 1], {0: j + 2}):
            ok_links = False
    step = 2
    while step < k:
        for base in range(0, k, 2 * step):
            repl = {}
            for j in range(base, base + step):
                repl[j + 1] = base + 1
            for j in range(base + step, base + 2 * step):
                repl[j + 1] = base + step + 1
            if sub(ids[base + step - 1], repl) != sub(ids[base + step], repl):
                ok_links = False
        step *= 2
    return ok_a1, ok_ak, ok_links, m, ts.size()


def main():
    ap = argparse.ArgumentParser(description="Inductive doubling HM_n witness generator")
    ap.add_argument('--check', type=int, nargs='+', default=[2, 3, 4, 5, 6, 7, 8],
                    help='Verify witnesses in free HM_n (and HM_{n+1} control) for given orders')
    ap.add_argument('--n', type=int, default=None, help='Single order n to inspect or emit Rocq for')
    ap.add_argument('--rocq', type=str, default=None, help='Emit standalone Rocq proof to path and compile')
    args = ap.parse_args()

    if args.n is not None:
        t0 = time.time()
        ok1, okk, okl, m, sz = verify_dag(args.n)
        c1, ck, cl, _, _ = verify_dag(args.n, hm_order=args.n + 1)
        k = 1 << (args.n - 1)
        print(f"n={args.n} (T_{args.n+1}): k={k}, m={m}, dag_nodes={sz} ({time.time()-t0:.3f}s)")
        print(f"  HM_{args.n}:     A1=w:{ok1}, Ak=w:{okk}, ALL_LINKS:{okl}")
        print(f"  HM_{args.n+1} ctrl: A1=w:{c1}, Ak=w:{ck}, ALL_LINKS:{cl}")
        assert ok1 and okk and okl and (not ck), "Verification failed!"
        if args.rocq:
            slot1, slot2, links, _ = build_witness(args.n)
            src = gen_rocq.gen(slot1, slot2, links, args.n, f"HM{args.n}_Inductive_Inconsistency")
            with open(args.rocq, 'w') as f:
                f.write(src)
            print(f"Wrote {args.rocq} ({len(src)} bytes); compiling with rocq...")
            p = subprocess.run(['rocq', 'compile', args.rocq], text=True, capture_output=True)
            print(p.stdout.strip())
            if p.returncode != 0:
                print(p.stderr, file=sys.stderr)
                sys.exit(p.returncode)
        return

    for n in args.check:
        t0 = time.time()
        ok1, okk, okl, m, sz = verify_dag(n)
        c1, ck, cl, _, _ = verify_dag(n, hm_order=n + 1)
        k = 1 << (n - 1)
        print(
            f"n={n:2d} (T_{n+1:2d}, {n+1:2d}-perm): k={k:4d}, m={m:3d}, dag_nodes={sz:6d} "
            f"| HM_{n}: ok={ok1 and okk and okl} | HM_{n+1} ctrl: Ak=w:{ck}, links:{cl} ({time.time()-t0:.3f}s)"
        )
        assert ok1 and okk and okl and (not ck) and cl


if __name__ == '__main__':
    main()
