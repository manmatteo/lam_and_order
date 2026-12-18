# GPU (MLX / Metal) for the HM_n term searches: measurements and recommendations

2026-11-30. Machine: M4 Pro (12 CPU cores, 16-core GPU, 24 GB unified memory). Python:
`scripts/mu_search/.venv_gpu` (mlx 0.32.5 with Metal, numpy 2.x, numba 0.67 with 12 threads).

Files (all new; nothing existing was modified):

| file | content |
|---|---|
| `scripts/mu_search/gpu_terms.py` | the module: models, points, term DAG evaluation, depth-2 product kernels, fingerprints, joins |
| `scripts/mu_search/gpu_test_terms.py` | correctness tests (31 checks; all pass, about 25 s, 0.9 GB peak) |
| `scripts/mu_search/gpu_bench_terms.py` | benchmarks, one configuration per process (MLX/Metal vs numpy vs numba) |
| `scripts/mu_search/gpu_synth_from_table.py` | `synth_from_table.py` rebuilt on the module (same exact DP) |
| `scripts/mu_search/state/gpu_bench/results.jsonl` | raw benchmark results (one JSON line per run) |

## 1. Headline

* **The synth_from_table bottleneck is gone.** For one row it took ~1.8 h (extrapolated). It now takes
  **0.05 s** of kernel time plus ~0.09 s of host prep. The full 8-row table, including GPU evaluation
  of the 2529 base terms, `nf` and the DP, takes **1.2 s** end to end (2.3 s with the CPU matcher,
  of which ~1 s is numba JIT).
* **Result on the current `state/cube_table.pkl`:** no depth-≤2 term realises any of its 8 rows.
  This covers every M_i(P,Q,R) with P, Q, R ranging over the 2529 depth-≤1 normal forms in all 9
  variables, and every depth-≤1 term. Two independent algorithms give 0 matches for all 8 rows: the
  per-row bitset kernel, and the 8-target hash join. A value mismatch is a proof, so this negative is
  sound. The DP therefore stops at A1/A2: "no exact system among the table-realising depth-≤2 terms".
* **The biggest win is algorithmic, not hardware.** A bit-parallel algorithm (§3.1) beats GPU brute
  force by ~10× and runs about as fast on the CPU (numba) as on the GPU. The GPU is a clear win on
  dense brute-force kernels: all-product fingerprints, multi-target joins, and sorting.

## 2. Measurements

All times are wall-clock in a warm process (JIT and Metal compilation excluded; prep listed
separately). "Peak" is the macOS *peak memory footprint* from `/usr/bin/time -l`. Metal buffers do
**not** show up in "maximum resident set size". The load average from other jobs was 2–4 during the
runs, which mostly affects the numba numbers: the same numba kernel measured 4.4 s and 6.1 s in two runs.

### 2.1 synth_from_table kernel (one target row, 512 cube points, 4 ops)

Base terms are depth-≤1 normal forms over a1..a8, w. N = 2529 is the real size; smaller N are seeded
random subsets. Work is 4·N³ candidate triples (6.5·10¹⁰ at N = 2529). "triples/s" = 4·N³ / kernel time.

| implementation | N=300 | N=1000 | N=2529 | triples/s (2529) | peak |
|---|---|---|---|---|---|
| numpy, the original synth_from_table loop (40-point prefilter) | 10.8 s | – | **≈ 6500 s (est.)** | 1.0·10⁷ | 0.15 GB (2+ GB at N=2529: int64 N²·40 temporaries) |
| MLX high-level ops port of the same loop | 0.65 s | – | ≈ 350 s (est.) | 1.9·10⁸ | 2.0–2.6 GB |
| numba one-hot brute force, 12 threads | 0.011 s | 0.26 s | 4.4–6.1 s | 1.1–1.5·10¹⁰ | 0.39 GB |
| **Metal one-hot brute force** (`find_products`, 2 words = 12 prefilter cols) | 0.005 s | 0.031 s | 0.55 s | 1.2·10¹¹ | 0.33 GB |
| Metal one-hot brute force, 1 word (6 cols) | | | 0.37 s | 1.8·10¹¹ | 0.33 GB |
| numba bitset (`find_products_bitset(device='cpu')`) | 0.002 s | 0.009 s | **0.065 s** | 1.0·10¹² | 0.39 GB |
| **Metal bitset** (`find_products_bitset(device='gpu')`) | 0.001 s | 0.012 s | **0.047 s** | 1.4·10¹² | 0.34 GB |
| host prep (column choice + tables), all fast variants | 0.07 s | 0.07 s | 0.09 s | | |

The estimated N = 2529 entries assume constant throughput from the measured N = 200/300/600 runs.
They are optimistic for numpy, which at that size allocates ~2 GB of int64 temporaries per (op, p).

Speedups at N = 2529, kernel only:

| comparison | factor |
|---|---|
| Metal one-hot vs numba one-hot (same algorithm) | 8–12× |
| Metal bitset vs numba bitset | 1.4× |
| bitset vs one-hot brute force | ~10× |
| best vs the original numpy loop | ~10⁵× |

Correctness at full size: on 3 planted targets (160, 136 and 4 hits) and one 2-value domain mask
(42 hits), Metal one-hot, numba one-hot and numba bitset returned identical hit sets. Every hit was
re-checked in numpy.

### 2.2 Other kernels

| workload | Metal (gpu_terms) | numba 12 thr | numpy | verdict |
|---|---|---|---|---|
| **8-target join** (`join_products`, all 8 table rows at once, N = 2529, 6.5·10¹⁰ triples) | **0.42 s** | 4.1 s | – | GPU 10× |
| same at N = 1000 | 0.11 s | 0.35 s | – | GPU 3× |
| **fingerprints of all products** (N = 500, one op, 512 cols, 6.4·10¹⁰ gathers) | **0.77 s** (8.3·10¹⁰ gathers/s) | 3.36 s (1.9·10¹⁰) | ≈ 320 s est. (2.0·10⁸) | GPU 4.4× |
| **DAG evaluation**, 5·10⁵ depth-2 terms × 1024 cols in 3 models (5.1·10⁸ gathers) | 0.129 s (4.0·10⁹/s; 6.8·10⁹ if values stay on GPU) | **0.118 s** (4.4·10⁹/s) | 1.25 s | tie; numpy 10× slower |
| same, 2·10⁵ terms | 0.049 s | 0.045 s | 0.52 s | tie (MLX high-level ops: 0.12 s, 1.4 GB) |
| **fingerprint hashing**, 2 × 3·10⁶ rows × 256 cols (host data) | 0.21 s | **0.068 s** | 4.3 s | **CPU wins 3×** (GPU pays the host→GPU copy) |
| **sort-merge join** of 3·10⁶ × 3·10⁶ uint64 fingerprints (`hash_join`) | **0.16–0.19 s** (MLX argsort) | – | 0.82 s (np.argsort) | GPU sort 4–5× |
| uint64 argsort alone, 3·10⁷ keys | 0.13 s | – | 2.5 s | GPU 19× |

Peaks: everything above stayed under 3.1 GB, most runs under 0.4 GB.

### 2.3 Where the CPU wins (plainly)

* **Gather-bound streaming kernels on small tables** (DAG evaluation, row hashing). The op tables are
  125–216 bytes and live in L1 on both devices. Each output byte costs about one table gather and
  4 byte loads, so both sides are memory-bound and numba matches or beats the GPU once the copy into
  MLX buffers is counted.
* **Bit-parallel kernels.** The numba bitset is within 1.4× of the tuned Metal version. The first
  Metal version (one 32-bit word per thread) was *slower* than numba (0.13 s vs 0.065 s); eight words
  per thread fixed that.
* **Small problems** (anything under ~10⁸ triples). Fixed costs dominate: ~0.07–0.09 s of host prep,
  a ~10–50 ms Metal compile on the first call of each template, and dispatch overhead.

The GPU wins clearly when each thread does a lot of arithmetic per byte loaded: brute force over
(p, q, r), all-product fingerprints, multi-target joins (hash + binary search per candidate), and sorting.

## 3. The module (`gpu_terms.py`)

### 3.1 Algorithms

* **One-hot brute force** (`find_products`). One thread per (op, p, q) loops over r. For the first
  K0 ≈ 10–12 prefilter columns, the allowed set {c : M_op(V_p[x], V_q[x], c) ∈ allowed[x]} is packed as
  S-bit masks into uint32 words, and r's values are packed as one-hot codes. One `AND` then tests
  6 columns (S = 5) or 5 columns (S = 6). Survivors are confirmed in-kernel on all remaining columns.
  Hits go to an atomic buffer; the exact count is returned, and the chunk is rerun once if the buffer
  overflowed.
* **Bitset** (`find_products_bitset`). For fixed (op, p, q) the admissible r form
  `AND_x B[x, U_x]`, where U_x is the allowed-c mask above and `B[x, U]` is the bitset of rows r with
  V_r[x] ∈ U. The AND runs column by column, most selective first, and stops when empty. The cost is
  ~N²·(N/32)·(few columns) instead of N³ with no prefilter/confirm split, and the result is exact on
  all columns. The r dimension is tiled (`r_tile=8192`), so the bitset table stays under ~100 MB even
  with 3 models and 1536 columns.
* **Column choice.** Greedy, on 20,000 sampled triples, picking at each step the column that kills
  most survivors. It costs ~70 ms. With the identity column order the kernels were 1.4–2.3× slower; with a 1024-sample choice,
  1.4–2.7× slower. Pass `col_order=` to reuse an order across calls
  with the same target.
* **Join** (`join_products`). The prefilter tests membership in the union of target values. Survivors
  get a Zobrist fingerprint over all columns (`h = Σ_x Z[x, v_x] mod 2^64`) and a binary search in the
  sorted target fingerprints. The host then confirms the exact vector.

### 3.2 API (all index results are numpy int64)

```python
models = G.load_models(['hm4_model_opus.txt', 'hm4_model_6a.txt', 'hm4_model_6b.txt'])  # verified on load
#   models.S (=6), models.sizes, models.tab_np[m, op-1, a, b, c], models.tab (flat mx.uint8)
pts = G.cube_points(models, vars, model_ids=[0])          # {s,t}^k, synth_from_table numbering
pts = G.random_points(models, vars, per_model, seed)      # or G.grid_points(models, vars)
pts = G.pullback_points(Q, env, vars)                     # eval(T, pts) == eval(nf(subst(T, env)), Q)
V   = G.eval_terms(terms, models, pts)                    # (len(terms), P) uint8 via a hash-consed TermDAG
dag, roots = G.TermDAG.from_terms(terms, vars); dag.add_node(op, i, j, k)
V   = G.eval_dag(dag, models, pts, roots, as_numpy=True, mem_budget=1 << 29)

hits = G.find_products_bitset(V, allowed, pts.col_model, models, ops=(1, 2, 3, 4),
                              p_idx=None, q_idx=None, r_idx=None, device='gpu' | 'cpu', col_order=None)
hits = G.find_products(V, allowed, pts.col_model, models, ops=..., p_idx=..., n_words=2)  # same output
hits = G.match_target(V, target_vec, pts.col_model, models)            # allowed = 1 << target
#   hits: rows (op, p, q, r);  allowed[x] = bitmask of permitted values at column x
rows = G.join_products(V, targets, pts.col_model, models)              # rows (op, p, q, r, t), exact
for op, p_rows, fp in G.iter_product_fingerprints(V, pts.col_model, models, ops=(1,)):
    ...                                                                 # fp: (len(p_rows), N, N) uint64
Z = G.zobrist(P, models.S, seed); h = G.hash_rows(V, Z)  # or G.hash_rows_np (identical values)
ia, ib = G.hash_join(hA, hB, device='gpu')                # all pairs with equal fingerprint
ia, ib = G.match_rows(VA, VB)                             # fingerprint join + exact row check
G.product_values(V, quads, pts.col_model, models)         # host helper: value vectors of (op, p, q, r)
G.synth_depth2(base_terms, pts, models, target_vec, nf=S.nf)  # distinct nfs of value-matching depth-2 terms
```

Example (runs as is in `scripts/mu_search`):

```python
import numpy as np, search_n4_k8 as S, gpu_terms as G
S.N = 4
models = G.load_models(['hm4_model_opus.txt', 'hm4_model_6a.txt', 'hm4_model_6b.txt'])
pts = G.grid_points(models, ['x', 'y', 'z'])                # 557 columns in 3 models
D1 = S.depth1(['x', 'y', 'z'])
V = G.eval_terms(D1, models, pts)
target = G.eval_terms([S.nf((2, D1[10], D1[40], D1[7]))], models, pts)[0]
hits = G.find_products_bitset(V, np.left_shift(1, target.astype(np.int64)), pts.col_model, models)
cands = {S.nf((int(o), D1[p], D1[q], D1[r])) for o, p, q, r in hits}    # exact nf confirm
```

## 4. Recommended usage in the searches

1. **Depth-2 synthesis against a value table or domain masks.** This covers synth_from_table,
   `search_n4_k8.candidates`, `search_n4_k8_v2.candidates_full` and `bridge_search`. Their numpy line
   `np.all((masks >> tab[V_p, V_q, V_r]) & 1, axis=2)` is exactly
   `find_products_bitset(V, allowed=masks, ...)`. Restrict `p_idx` / `q_idx` / `r_idx` when one argument
   must be a variable. Use `device='gpu'`, or `'cpu'` when the GPU is busy; they are within 1.4×.
   `gpu_synth_from_table.py` is the worked example.
2. **Many targets at once** (all 8 rows, a set of bridge or link values): use `join_products`.
   It is 10× numba at N = 2529.
3. **The DP / glue / meet-in-the-middle joins** (`search_n4_k8` DP, `glue3`, `meet_a3_glue`). Today
   every candidate gets `nf(subst(T, env))` in Python before the join. Instead:
   * evaluate each candidate on `pullback_points(Q, env_left/right, AX)` with Q ≈ 256 random points per
     model in all 3 models;
   * hash with `hash_rows` (or numba);
   * join with `hash_join`;
   * run the exact `nf` only on matched pairs.

   This is sound (equal nf ⇒ equal fingerprints), and collisions are removed by the `nf` check. The test
   suite verifies the pullback identity on all 7 real k = 8 links. Once kernels take ~0.05 s, the
   Python `nf` on candidates becomes the bottleneck (roughly 10⁵–10⁶ calls/s, depending on term size), so this is where the next real
   gain is.
4. **Bigger base sets** (deeper terms, more variables). The bitset kernel scales as N³/32. Extrapolating
   from N = 2529: ~3 s at N = 10⁴ and ~1.5 min at N = 3·10⁴ on the GPU, against ~35 s and ~15 min for
   one-hot brute force. Beyond that, use meet-in-the-middle on fingerprints (item 3) rather than larger products.
5. **Use the CPU for** evaluation and hashing of host-resident data (numba is as fast or faster).
   Keep values on the GPU (`eval_dag(..., as_numpy=False)`) only when the next step is a GPU kernel.
6. **Always confirm positives with `nf`.** Value matches are only a prefilter for the free algebra.
   In test 5, one target had 3 depth-2 terms with a *different* normal form that agree with it on all
   557 points of the three models. Negatives (no value match) are proofs.

## 5. Pitfalls

* **Lazy evaluation.** MLX builds a graph and runs nothing until `mx.eval(...)` or `np.array(...)`.
  Without an `mx.eval` per chunk, a chunk loop materialises everything at the end, and timing
  measures only graph construction. The module calls `mx.eval` after every dispatch.
* **dtypes.** Keep values `uint8` and indices `int32`. The high-level-ops port spends most of its
  memory on int32 index tensors (N²·40·4 bytes per p-chunk), which is why it peaked at 1.7–2.6 GB at
  N ≤ 600 and was 100–600× slower than the custom one-hot kernel on the synth workload (2.4×
  slower on DAG evaluation). Fingerprints are `uint64`; MLX supports
  uint64 sums and argsort, and unsigned ordering over the full 64-bit range was checked.
* **Custom kernels.** Use `mx.fast.metal_kernel`. Template ints (S, words per thread, …) are
  compile-time constants: each distinct combination compiles once per process (~10–50 ms), so warm
  up before timing. Atomic outputs need `atomic_outputs=True` and `init_value=0`.
* **Chunk sizes.** Keep every dispatch to ~0.5 s or less (the macOS GPU watchdog kills long command
  buffers; a busy display makes it worse). The module chunks over p with `work_per_dispatch` (4·10⁹
  triple tests for one-hot, 2·10⁹ for bitset). `eval_dag` chunks columns so the node table stays
  under `mem_budget` (512 MB). Hit buffers default to 2¹⁸ hits, with exact-count reruns.
* **Memory accounting.** GPU buffers appear in the *peak memory footprint* of `/usr/bin/time -l` and
  in `mx.get_peak_memory()`, not in RSS. `mx.array(numpy)` copies, even on unified memory. Use
  `mx.set_memory_limit` for a hard cap (the benchmarks use 5 GB).
* **numba.** The first call JIT-compiles (~1 s); exclude it from timings (one of my own early numbers
  included it, and that number was 10× off). The 12 threads compete with other jobs, so numba
  timings varied by up to 40% under load (4.4 s vs 6.1 s); GPU timings were stable.

## 6. The Apple Neural Engine

Not usable for this, in practice.
* **Access.** The ANE is reachable only through Core ML (or the private `ANECompiler`), as a
  statically compiled graph of fp16/int8 tensor ops: convolutions, matmuls, elementwise ops. Core ML
  decides per layer whether it actually runs on the ANE, and silently falls back to GPU/CPU otherwise.
* **Primitives.** There are no integer gathers or table lookups, no bit operations, no atomics and no
  data-dependent control flow. Those are exactly what these kernels are: byte-table lookups, AND/ctz
  on bitsets, early exit, hit appending.
* **Workaround cost.** The only encoding would be a one-hot matmul per op application (fp16 is exact
  for values < 6). That inflates the work by ~S³ = 125–216×, needs ~one Core ML call per term level,
  and gives up the early exit that makes the bitset algorithm fast.

The GPU (Metal via MLX) and the CPU (numba) cover this workload.

## 7. Reproducing

```sh
cd scripts/mu_search
.venv_gpu/bin/python gpu_test_terms.py                            # 31 checks, ~25 s, < 1 GB
.venv_gpu/bin/python gpu_synth_from_table.py [table.pkl] [cpu|gpu] # synth_from_table, ~1-2 s
/usr/bin/time -l .venv_gpu/bin/python gpu_bench_terms.py synth gpu_bitset 2529   # one bench line
#   synth: gpu | gpu1w | gpu3w | gpu_bitset | numba | numba_bitset | numpy | mlx_naive   <N>
#   join: gpu | numba <N>     fp: gpu | numba | numpy <N>
#   eval: gpu | mlx_ops | numpy | numba <n_terms>     hash: gpu | numpy | numba <n_rows>
```
