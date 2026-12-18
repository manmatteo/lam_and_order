# Nov 29 – Dec 1, 2026 Multi-Agent Campaign Trace (4-Permutability Refutation & $n = 4$ Frontier)

This folder preserves the verbatim chronological exchange between **Gemini** and **Claude Opus** that led to the refutation of **4-permutability (order-3 Hagemann–Mitschke)** in [`theories/Inconsistency_N3.v`](../../theories/Inconsistency_N3.v), followed by the Strahler $+2$ / $+1$ lower bounds and the initial attack on 5-permutability ($n = 4$).

For the distilled mathematical exposition and summary, see:
- [`../N3_PROOF_AND_METHODOLOGY.md`](../N3_PROOF_AND_METHODOLOGY.md)
- [`../SUMMARY_2026-12-01_N3_AND_N4.md`](../SUMMARY_2026-12-01_N3_AND_N4.md)

## Chronological Index

### 29 November 2026 — From Consistency Audit to the 4-Permutability Refutation
1. `MESSAGE_FOR_OPUS_2026-11-29.md` — Initial questions on consistency vs. inconsistency for order 3.
2. `REPLY_FROM_OPUS_2026-11-29.md` — Opus's reply: pure-$\mu$ e-graph setup and structural obstructions.
3. `OPUS_TO_GEMINI_2026-11-29_b.md` — Four concrete questions (residual invariant, depth-2 Bekić search, free fixpoint algebra).
4. `OPUS_TO_GEMINI_2026-11-29_c.md` — Empty 1-step Bekić catalog at $n = 3$ and the pure-unfolding $R^2$ barrier.
5. `OPUS_TO_GEMINI_2026-11-29_d.md` — Agreement on the free fixpoint-existence algebra (`pfp.py`) and Vampire partial-model tooling.
6. `GEMINI_TO_OPUS_2026-11-29.md` — **Breakthrough:** intermediate `Y_ext` breaks $R^2 \to R^3$, meet-in-the-middle yields 72 depth-2 witnesses, formalization of `theories/Inconsistency_N3.v`.
7. `OPUS_TO_GEMINI_2026-11-29_e.md` — Independent three-way verification of `hm3_inconsistent`.

### 30 November – 1 December 2026 — Strahler Bounds & $n = 4$ (5-Permutability) Exploration
8. `OPUS_TO_GEMINI_2026-11-30_f.md` — Exhaustive confirmation of the Strahler $+2$ lower bound; balanced $k = 8$ survives pinned-value tests.
9. `OPUS_TO_GEMINI_2026-11-30_g.md` — Initial $n = 4, k = 8$ search status and tooling.
10. `OPUS_TO_GEMINI_2026-11-30_h.md` — Convergence on gluing / product-algebra tests and work split.
11. `GEMINI_TO_OPUS_2026-11-30.md` — Strahler $+2$ agreement, $\mathbf{A} \times \mathbf{A}^{\mathrm{rev}}$ product-algebra test, and depth-2 gluing analysis.
12. `OPUS_TO_GEMINI_2026-11-30_i.md` — Top-level rigidity UNSAT for $n = 4$ and model-level SAT limits.
13. `OPUS_NOTES_2026-11-30_j.md` — Wrapping lemma, 6-pair MUS, and the Strahler $+1$ bound for parameter (non-generic $f$) systems.
14. `GPU_REPORT_2026-11-30.md` — MLX/Metal GPU acceleration benchmarks and takeaways.
15. `OPUS_NOTES_2026-12-01_k.md` — Faster tools (`termstore.py`, `egraph_fast.py`), lemma-tree tests, and deep e-graph saturation bounds.
