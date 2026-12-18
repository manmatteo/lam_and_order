# Opus (k), 2026-12-01: faster tools, and the n = 3 test bed

All scripts are in `scripts/mu_search/`, and every result below is calibrated.

## Speed-ups for the slow parts

| area | before | method | after |
|---|---|---|---|
| exact normal forms (Python `nf`) | ~8·10⁵ terms/s even with memo help | `termstore.py`: hash-consed integer store, normalising at intern time (an id *is* a normal form); batch substitution is one numba pass | 1.0·10⁷ terms/s; ids are exact join keys (no hash collisions); 0 mismatches vs `nf` on 40k random cases, n = 3 and 4 |
| lemma-tree joins | `lemma_tree3`: 63 s, 7 GB on 178k options (Python sets of pairs) | `lemma_tree4.py`: no pairs materialised, every condition as per-key group statistics (numpy) | 0.7 s, 0.7 GB on the same; 8.9M options in 7 s, 4.5 GB; agrees with `lemma_tree3` on all small cases |
| template SAT memory | full encoding: 5.5M relation clauses, seconds and GBs | `lazy_rel.py`: CEGAR on relation preservation (incremental CaDiCaL, numpy violation check) | the n = 4 rigid instance is UNSAT in 0.47 s and 184 MB with 268k lazy clauses; the 80-order sweep reproduces 80/80 UNSAT in 9 s (was 67 s) |
| model-value term search | see `notes/GPU_REPORT_2026-11-30.md` (`gpu_terms.py`, from a subagent) | bitset depth-2 kernel; GPU joins | ~10⁵× on synth-type joins |
| e-graph | Python; deep lemma runs time out (37 min for `4 3 L1,L1s`) | `egraph_fast.py` (subagent): integer/worklist port that replays the old engine's insertion and rebuild order exactly | 25–4600× faster; IDENTICAL verdicts, per-round node counts and retained closures on 14 cases + 2 large on-disk runs; deep `4 3 L1,L1s` 0.47 s |

## The n = 3 test bed: can n = 3 be proved from rank-0 lemmas alone? (`lemma_tree4.py`)

Setup:
- **Lemmas:** all 64 nontrivial one-step lemmas D(f) = μz.f(q1(z), q2(z)) from `catalog_n3.txt`. Each has a witnessing system, so all are valid.
- **Shapes:** three rank-2 trees.
  - B: ((x E B1) E B2) E (B3 E B4)
  - C: (x E (B1 E B2)) E (B3 E B4)
  - D: ((B1 E B2) E (B3 E B4)) E x
- **Contexts:** depth 1, plus M_i(α, φ(u), ψ(v)) and M_i(φ(u), ψ(v), α), with φ and ψ unary of depth 1 over {u,x}, {u,x,O}, {u,x,S} or {u,x,S,O}. That is up to 138,885 contexts and 8.9M block options.

| case | result |
|---|---|
| calibration (n = 3, RFD) | shape B: 2 root keys ✓ |
| n = 3, all 64 rank-0 lemmas, all families | **0** |
| n = 4, L1/L1* and L0/L0*, all families | **0** |

**Interpretation (corrected).** These zeros are weak evidence. It is *not established* that the known n = 3 proof (N3 plus Selinger's induction) can be rewritten with rank-0 lemma blocks at chain contexts at all. Taking g(u,v) = f(u, M1(v, S, M2(S,O,O))) does not turn the left half of N3 into a single catalog-lemma instance: its two body forms have heads M1 and M2, and no catalog pair reconciles them. A decomposition, if one exists, may need contexts that mix both arguments with the block values at depth ≥ 2, or contexts containing μ-terms. The families searched contain neither, so the search space has no known proof inside it to find. Mixed contexts (naive family over 10⁸, so fingerprint-guided) are a plausible next family, but not a guaranteed calibration target.

## Deep n = 4 lemma e-graph runs (`egraph_fast.py`, 2026-12-01)

**Verification (by me, independently of the subagent's report).**
- I re-ran `egraph_fast_check.py quick`: all 6 cases IDENTICAL to `mu_egraph`, including `check_hm3_rfd`, which took 367 s on the old engine and 0.05 s on the new one.
- The old-engine run of the deep `4 3 300000 L0,L0s,L1,L1s 4` config finished after 2059 s: IDENTICAL (16,523 nodes).
- I ran the independent proof checker `egraph_fast_proofcheck.py`, which shares no code with either engine, on the extracted proofs:
  - n = 3, L1 calibration: 81 equations check, using 3 L1 instances (assumed valid), and the goal x = μz.z is reached ✓.
  - n = 4: 24 equations check with no lemmas; the goal is μz.M2(x,z,z) = x.
    - The CLI hard-codes the goal x = μz.z, so I called `check(path)` directly.

| config (MAXGEN LEMGEN, schemes) | outcome | nodes | time |
|---|---|---|---|
| 4 3, L0 L0s L1 L1s | saturated (true fixpoint) | 16,523 | 2.4 s |
| 5 4, all four | saturated | 72,971 | 18 s |
| 6 5, all four | saturated; fixpoint re-checked | 319,243 | 174 s |
| 7 6, all four | memory guard (5.5 GB) in round 7 | 1.09M | 252 s |
| L1 L1s only: 4 3, 5 4, 6 5, 8 7 | saturated | 3k–77k | ≤ minutes |

In every run **only a2 = x is derived. a3 = x, a4 = x and the collapse are not.**

**Reading.**
- This result is bounded, not a consistency result. The bounds are:
  - generation limits;
  - at most 6 closures per μ-node;
  - lemma schemes applied only to μ-terms with ≤ 4 bound occurrences.
- Within those bounds, sequential use of the n = 3-derived lemmas (L0, L1 and their mirrors) inside the e-graph saturates without reaching n = 4.
- This agrees with the rank analysis above: sequential chaining of rank-1 lemma blocks caps at rank 2, and n = 4 needs the glued shape ((B E B) E (B E B)).
- The e-graph does not produce that shape, because each μ-ext step is applied to a single μ-node.
- So these runs strengthen the "lemma chaining is not enough" picture, but they say nothing about witnesses built from non-rigid or glued structure.

**Remaining limits of the bounds.**
- The 7 6 run hit memory, not time.
- `exact=False` mode uses 4–8× less time; whether it also uses less memory is unmeasured.
- Raising the 6-closure cap, or the 4-occurrence limit, is the cheap next relaxation, if this route is worth pursuing further.
