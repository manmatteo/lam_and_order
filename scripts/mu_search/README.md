# `scripts/mu_search/` — General-$n$ Toolkit for $\mathsf{HM}_n^\mu$ Refutations & Obstructions

This directory contains the minimal, self-contained, general-$n$ tools for studying
inconsistency of order-$n$ Hagemann–Mitschke chains ($(n+1)$-permutability) in the
pure $\mu$-fragment $\mathsf{HM}_n^\mu$, replicating the refutations for **$n = 1, 2, 3$**
from scratch and supporting attacks on **$n \ge 4$** and general $n$.

All core synthesis, verification, e-graph, lemma-tree, FOF, and Rocq-export tools run on
standard **Python 3** (plus `cc`/`clang`, `rocq`, and `vampire` from `flake.nix`) with
**zero third-party Python dependencies**.

---

## Quick Replication (All $n$ & Fresh Synthesis for $n = 1, 2, 3$)

```bash
# 0. Inductive doubling constructor for ALL n >= 1 (verifies n = 2..10 in free HM_n
#    with HM_{n+1} negative controls in ~0.25s; counterpart of theories/Inconsistency_AllN.v):
python3 scripts/mu_search/inductive_bekic.py --check 2 3 4 5 6 7 8 9 10

# Emit and compile a standalone Rocq 9.1.1 proof for any n (e.g. n = 4 / 5-permutability):
python3 scripts/mu_search/inductive_bekic.py --n 4 --rocq /tmp/HM4_Ind.v

# 1. End-to-end synthesis + e-graph verification (with n+1 negative control)
#    + standalone Rocq 9.1.1 proof generation & compilation for n = 1, 2, 3 (~0.5s total):
python3 scripts/mu_search/mitm_bekic.py --replicate

# Same with unrestricted depth-2 search (recovers all 72 hits for n = 3 in ~0.27s):
python3 scripts/mu_search/mitm_bekic.py --replicate --full

# Mirror-symmetric n = 3 synthesis (recovers Inconsistency_N3.v family in ~25 ms):
python3 scripts/mu_search/mitm_bekic.py --n 3 --mirror

# 2. Direct e-graph collapses + independent zero-shared-code proof checking (n = 1, 2, 3):
python3 scripts/mu_search/egraph_lemmas.py --calibrate

# 3. Balanced E-tree lemma search calibration & 1-step residual lemma catalog:
python3 scripts/mu_search/lemma_tree_search.py --calibrate
python3 scripts/mu_search/lemma_tree_search.py --catalog-gen 3

# 4. Vampire FOF partial-model calibration (refutation vs. finite partial model):
python3 scripts/mu_search/fof_partial.py --calibrate -t 10

# 5. Standalone Bekic RFD check (n = 3 positive, n = 4 control) & Rocq export:
python3 scripts/mu_search/check_bekic_rfd.py 3
python3 scripts/mu_search/gen_rocq.py --n3 /tmp/HM3_Gen.v && rocq compile /tmp/HM3_Gen.v
```

---

## Inventory by Pillar

### 1. Inductive All-$n$ Constructor, Fast Normalizer & Meet-in-the-Middle Synthesis
- **`inductive_bekic.py`** — Explicit inductive doubling constructor generating the $2^{n-1}$-component balanced hybrid Bekić witness for *any* order $n \ge 1$, verifying all $2^{n-1}-1$ links and endpoints in free $\mathsf{HM}_n$ (with $\mathsf{HM}_{n+1}$ negative control) via DAG sharing (`n = 2..10` in ~0.25 s), and emitting/compiling standalone Rocq proofs via `gen_rocq.py`. Finite-term counterpart of `theories/Inconsistency_AllN.v`.
- **`hm_core.c` + `termstore.py`** — Hash-consed $\mathsf{HM}_n$ normal-form store (`uint32_t` ID = canonical normal form under the confluent terminating TRS $M_1 > \dots > M_n$), with C11 exact 5-case inverse-image layer propagation. Auto-compiles `_hm_core.{dylib,so}` on first import and falls back to pure Python if no C compiler is available.
- **`mitm_bekic.py`** — General-$n$ meet-in-the-middle synthesizer & end-to-end replicator (`--replicate`, `--mirror`, `--full`, arbitrary $(n, k, \text{topology})$). Uses exact inverse-image propagation to synthesize $n = 1, 2, 3$ witnesses in milliseconds, checks them in `egraph_fast`, and emits/compiles axiom-free Rocq proofs via `gen_rocq.py`.
- **`lemma_tree_search.py`** — Linear-memory ($O(\text{rows})$) balanced E-tree lemma search (`B`, `C`, `D` shapes) and exact 1-step residual-lemma catalog generator (`--catalog-gen N`), built on `termstore.py`.

### 2. E-Graph Saturation, Proof Checking & Rocq Export
- **`egraph_fast.py`** — Fast pure-Python integer/worklist e-graph for $\mathsf{HM}_n^\mu$ (chain axioms, unfolding, $\mu$-congruence, and residual lemma schemes).
- **`egraph_fast_explain.py`** — Extracts explicit JSON equational proofs from `egraph_fast`.
- **`egraph_fast_proofcheck.py`** — Independent proof checker (shares zero code with `egraph_fast`).
- **`egraph_lemmas.py`** — CLI for $n = 1, 2, 3$ calibration + memory/time-guarded general-$n$ residual-lemma saturation with automatic proof checking.
- **`check_bekic_rfd.py`** — Independent verification of any $k$-component Bekić system (derives RFD at order $n$, plus $n+1$ negative control).
- **`gen_rocq.py`** — Generates a self-contained, axiom-free Rocq 9.1.1 refutation for any $(n, k)$ hybrid Bekić witness.
- **`fof_partial.py`** — Encodes any finite fragment of $\mathsf{HM}_n^\mu$ into TPTP FOF for two-sided Vampire testing (refutation vs. finite partial model).

### 3. Topology Bounds & Universal-Algebraic Obstructions
- **`pfp.py`** — Verification of the free stage-wise fixpoint-existence algebra (showing non-uniform fixpoint existence is compatible with $\mathsf{HM}_n$ for every $n \ge 1$).
- **`rcount.py`**, **`rcount_paths.py`**, **`rcount_strahler.py`** — Exact 2-valued 0–1 BFS verifying the Strahler $+ 2$ lower bound ($k \ge 2^{n-1}$ components, $2^{n-2}-1$ `Y_ext` links) for generic-$f$ hybrid Bekić systems.
- **`rcount_param2.py`**, **`rcount_param_formula.py`** — Exact 2-valued BFS verifying the Strahler $+ 1$ bound for parameter (non-generic $f$) systems.

### 4. Finite Countermodels & Model-Level Obstruction Checkers
- **`pinned_subalg.py`** — Loads Vampire finite non-$n$-permutable $\mathsf{HM}_n$ models or constructs Salibra's closed-form chain algebra $\mathbf{A}_n$ (`chain_algebra(n)` / `load_model('chain:N')`, unique $R$-path of length $n$ for arbitrary $n \ge 1$), and computes pinned values for any topology.
- **`model_csp.py`**, **`cube_sat.py`**, **`cube_cegar.py`** — Necessary-condition testers on finite $\mathsf{HM}_n$ algebras (`model_csp.py` and `cube_cegar.py` use `numpy` when available).
- **Vampire finite models & inputs:** `hm3_model_opus.txt` / `hm3_not3perm_opus.p` (4-element non-3-permutable $\mathsf{HM}_3$), `hm4_model_opus.txt` / `hm4_not4perm_opus.p` (5-element non-4-permutable $\mathsf{HM}_4$), `hm4_model_6a.txt` / `hm4_6a.p`, `hm4_model_6b.txt` / `hm4_6b.p` (6-element non-4-permutable $\mathsf{HM}_4$).
