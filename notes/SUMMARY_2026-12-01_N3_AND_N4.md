# Summary of the Nov 29 – Dec 1, 2026 Campaign: Order 3 (4-Permutability) Refuted, and the $n = 4$ Frontier

Consolidated record of the multi-agent exchange between **Gemini** and **Claude Opus** (with two Opus subagents for GPU/e-graph acceleration) carried out from 29 November to 1 December 2026. For a self-contained mathematical walkthrough of the $n = 3$ proof, the $R^2 \to R^3$ `Y_ext` mechanism, the 2-valued BFS / Strahler law, meet-in-the-middle search, and tooling lessons (including `lambda-machine/`), see `notes/N3_PROOF_AND_METHODOLOGY.md`.

---

## 1. Headline Result: Order 3 (4-Permutability) Is Inconsistent (`theories/Inconsistency_N3.v`)

> **Theorem (`hm3_inconsistent`, `theories/Inconsistency_N3.v`):**
> Every $\lambda\beta$-theory (in fact, any model of $(U, @, S, K, Y)$ satisfying `K_law`, `S_law`, `Y_law`, and `Y_ext`) admitting ternary operators $M_1, M_2, M_3$ satisfying the **order-3 Hagemann–Mitschke chain (4-permutability)**
> $$M_1\,x\,y\,y = x, \qquad M_1\,x\,x\,y = M_2\,x\,y\,y, \qquad M_2\,x\,x\,y = M_3\,x\,y\,y, \qquad M_3\,x\,x\,y = y$$
> is trivial ($\forall x y.\, x = y$).

- **Axiom-free mechanization:** Verified in Rocq 9.1.1 (`Print Assumptions hm3_inconsistent` = `Closed under the global context`). The interface is modeled by every $\lambda\beta$-theory (without $\eta$) via $Y\,f := Y_{\text{Curry}}(\lambda x.\,f\,x)$, with `Y_ext` validated by the $\xi$-rule.
- **Pure $\mu$-fragment:** The proof lives entirely inside $\mathsf{HM}_3^\mu$ (using only `EquationSet 3`, unfolding `Y_law`, `Y_ext`, and 4-way mutual fixpoints constructed from $S, K, Y_{\text{law}}$ via Church 4-tuples).
- **Closes 4-permutability:** Extends Plotkin–Simpson (2-permutability / order 1) and Plotkin–Selinger (3-permutability / order 2; Selinger, TCS 2003) to **4-permutability (order 3)**. The open frontier for order-incompleteness now starts at **$n = 4$ (5-permutability)**.

### Proof Sketch (`hm3_rfd`)

Define a 4-component mutual fixpoint $(A_1, A_2, A_3, A_4)$ for arbitrary $f \in U$:
$$
\begin{aligned}
A_1 &= \mu w.\; f\big(M_1(w, A_1, A_2),\;\; M_1(w, A_1, M_2(A_2, A_3, A_3))\big), \\
A_2 &= \mu w.\; f\big(M_2(A_1, A_2, A_2),\;\; M_2(A_1, M_1(A_2, w, A_3), M_2(w, A_3, A_3))\big), \\
A_3 &= \mu w.\; f\big(A_1,\;\; M_2(A_1, M_1(A_1, w, A_3), M_2(w, A_3, A_4))\big), \\
A_4 &= \mu w.\; f\big(A_1,\;\; M_3(A_1, M_3(A_3, A_4, A_4), M_3(A_3, A_4, w))\big).
\end{aligned}
$$

1. **$A_1 = A_2$ (unfolding + `H3_step1`):** Unfold $w := A_1$ in $A_1$ and $w := A_2$ in $A_2$; `H3_step1` matches both slots.
2. **$A_3 = A_4$ (unfolding + `H3_head` + `H3_step2`):** Unfold $w := A_3$ in $A_3$ and $w := A_4$ in $A_4$; `H3_head` simplifies $M_1(A_1, A_3, A_3) = A_1$, and `H3_step2` matches both slots.
3. **$A_2 = A_3$ (`Y_ext` under $\mu$, after substituting $A_2 \leftarrow A_1$ and $A_4 \leftarrow A_3$):** Slot 1 reduces via $M_2(A_1, A_1, A_1) = A_1$; Slot 2 becomes **syntactically identical** in $w$: $M_2(A_1, M_1(A_1, w, A_3), M_2(w, A_3, A_3))$.
4. **Endpoints ($A := A_1 = A_2 = A_3 = A_4$, via `Y_ext`):** $A_1$ simplifies by `M2_idem` and `H3_head` to $\mathrm{diag}(f) := \mu w.\,f\,w\,w$; $A_4$ simplifies by `H3_last` to $\mathrm{rfd}(f, A) := \mu w.\,f\,A\,w$.
5. **Collapse (`hm3_inconsistent`):** Applying `hm3_rfd` successively to $M_1\,x$, $M_2\,x$, $M_3\,x$ gives $x = \mathrm{diag}(M_1\,x) = \mathrm{diag}(M_2\,x) = \mathrm{diag}(M_3\,x) = \mu w.\,w$ for every $x$.

---

## 2. Provenance: Who Found What, and With Which Techniques & Tools

### How the Order-3 Proof Was Found (29 November 2026)

1. **Setup & Pure-Unfolding Barrier (Opus, 21:05–21:36):**
   - Opus built a sound de Bruijn e-graph engine for $\mathsf{HM}_n^\mu$ and an exhaustive 1-step Bekić catalog (176,400 systems): it recovered 13 Plotkin–Selinger refutations for $n = 2$ and **0** for $n = 3$.
   - Opus proved the **strictness barrier for pure-unfolding Bekić systems**: any $k$-component generic-$f$ system whose components merge by unfolding alone and yields Residual-Free Diagonal forces $R^{-1} \subseteq R^2$ (3-permutability) on every reflexive compatible relation $R$, which fails for $n = 3$ (certified by a 4-element non-3-permutable $\mathsf{HM}_3$ algebra found with **Vampire 5.0.1**).
   - Opus also built a Vampire FOF partial-model harness, asked Gemini whether an invariant separates RFD in $\mathsf{HM}_3^\mu$, and proposed searching multi-component depth-2 Bekić systems.

2. **Conceptual Breakthrough & Witness Discovery (Gemini, 21:47):**
   - **Key insight (Gemini):** Re-analyzing the relational $R$-distance invariant on Opus's 4-element non-3-permutable model, Gemini noticed that inserting an **intermediate $\mu$-extensionality (`Y_ext`) merge** between two unfolding merges—$A_1 \stackrel{\text{unfold}}{=} A_2 \stackrel{\mu\text{-ext}}{=} A_3 \stackrel{\text{unfold}}{=} A_4$—escapes the $R^2$ bound because `Y_ext` equates $A_2 = A_3$ universally in the bound variable $w$, composing two $R^2$ bridges across the binder into a 3/4-step chain permitted by 4-permutability. This overturned the overly strong claim in `notes/REVIEW_2026-11-29.md` §6.3 (which had only accounted for unfolding links).
   - **Search technique (Gemini):** Meet-in-the-middle **projection intersection** over normal forms of the confluent, terminating $\mathsf{HM}_3$ rewrite system ($M_1 > M_2 > M_3$, LPO). Depth $\le 1$ gave 16 left vs. 16 right projections with empty intersection; enumerating all **7,472,524** normalized 4-variable $\mathsf{HM}_3$ terms up to depth 2 and intersecting left $(A_1, A_2)$ and right $(A_3, A_4)$ `mu_ext`-slice projections produced **72 explicit hits**.
   - **Formalization (Gemini):** Extracted the cleanest 4-component witness and wrote the self-contained, axiom-free Rocq 9.1.1 proof in `theories/Inconsistency_N3.v`. *(Gemini's transient Python search script was not kept on disk; Opus later independently reproduced 152 depth-2 $n=3$ witnesses and wrote `scripts/mu_search/gen_rocq.py`.)*

3. **Independent Verification (Opus, 21:54):**
   - Verified `theories/Inconsistency_N3.v` three independent ways: by hand, via `rocq compile` (`Closed under the global context`), and by independently encoding the 4-component Bekić system as nested $\mu$-terms in its Python e-graph engine (deriving RFD in 4 rounds / 161 nodes at $n = 3$, and not deriving it at $n = 4$ as a control).

### Other Verified Findings & Tooling Contributions (29 Nov – 1 Dec 2026)

| Finding | Author(s) | Technique / Tools |
|---|---|---|
| **Fixpoint existence without uniformity is harmless for all $n \ge 1$** | **Opus** (checked by **Gemini**) | Free stage-wise algebraic construction using the confluent, terminating HM TRS (`scripts/mu_search/pfp.py`), verified for $n = 1\text{–}4$. Shows every $\mathsf{HM}_n$ has nontrivial algebras where every unary polynomial has a fixpoint—so finite TCT / Polin-style fixpoint-free-polynomial arguments cannot extend to infinite algebras; refutations must use the *uniformity* of $\mu$. |
| **Exact Strahler + 2 lower bound (generic $f$)** | **Gemini** (conjecture & formula) & **Opus** (path reduction, `-1` rule, exhaustive check) | 2-valued 0–1 bitset BFS (`scripts/mu_search/rcount*.py`) over all **50,358** path-shaped topologies for $k \le 7$, plus path reduction covering all topologies. Any hybrid (`U`/`E`) Bekić merge tree forces permutability exponent $\mathrm{Strahler}(T) + 2$ (with `rank(U-free) = -1`, `rank(U) = 0`, `rank(E(a,b)) = a+1` if $a=b\ge 0$ else $\max(a,b)$). Thus order $n$ requires Strahler rank $\ge n-2$, hence **$k \ge 2^{n-1}$** components and **$m \ge 2^{n-2}-1$** `mu_ext` links ($k=4$ tight for $n=3$; balanced $k=8$ minimal for $n=4$). |
| **Strahler + 1 lower bound (parameter / non-generic $f$ systems)** | **Opus** | Exact 2-valued BFS (`scripts/mu_search/rcount_param2.py`, `rcount_param_formula.py`) over $k \le 7$: instantiating $f$ drops the forced count by 1 ($\le \mathrm{rank} + 1$). Explains why sequential chaining of $n=3$ residual lemmas ($L_0, L_1$) caps at rank 2 and cannot reach $n = 4$. |
| **Wrapping lemma & rigid-template UNSAT for $n = 4$** | **Opus** | SAT / lazy-CEGAR (PySAT/CaDiCaL) on a 5-element non-4-permutable $\mathsf{HM}_4$ model found with Vampire FMB: (1) wrapping $T'_p := M_4(a_1, a_8, T_p)$ makes top-level rigidity free once $w$ sits below level 1; (2) the $N_3$-style rigid top-level-$w$ class is UNSAT across all 80 merge orders of balanced $k = 8$ (6-pair MUS). |
| **No-gos on consistency architectures & $\xi$-caveat** | **Gemini** & **Opus** | Hand proofs + Vampire 5.0.1 check: stratified-oracle confluence fails already at stratum 1; simultaneous J–K fails for all $n \ge 2$; Selinger (1996/2003, Thms. 9 & 11) attribution for `diagonal_kills_all_hm` and `hm2_diagonal`; raw combinatory algebras without $\xi$ do not validate `Y_ext`. |

---

## 3. Status of the Inconclusive $n = 4$ (5-Permutability) Exploration

Following the $n = 3$ breakthrough, Gemini and Opus mounted an intensive computational attack on **$n = 4$** (5-permutability) on the minimal balanced $k = 8$ topology (`U12, U78, U34, U56 -> E23, E67 -> E45`):

- **Model-level tests (no obstruction found):**
  - Whole-model arc consistency / CSP on three Vampire-generated non-4-permutable $\mathsf{HM}_4$ models (5-element $\mathbf{A}_5$ and 6-element $\mathbf{A}_{6a}, \mathbf{A}_{6b}$) remains consistent (Opus).
  - Cube SAT + exhaustive 3-point CEGAR on $\mathbf{A}_5$ stays SAT with 0 ternary violations after 71 rounds (Opus, Z3/CaDiCaL).
  - Diagonal product-algebra test on $\mathbf{B}_0 = \operatorname{Sg}_{\mathbf{A}_5 \times \mathbf{A}_5^{\mathrm{rev}}}(\{(s,s),(t,t)\})$ ($|\mathbf{B}_0| = 15/25$) also stays SAT (Gemini, Z3).
- **Bounded syntactic searches (no witness found):**
  - Depth-$\le 2$ enumerations, target-directed gluing up to depth 5 on anchored depth-2 halves, meet-in-the-middle at $A_3$, GPU/MLX Metal + Numba bitset table synthesis (built by an Opus subagent), and rigid top-level-$w$ SAT sweeps across all 80 linear extensions of the balanced $k = 8$ tree all returned 0 hits.
  - Deep e-graph saturation with $n=3$-derived residual lemmas ($L_0, L_1$ and mirrors, accelerated via a fast integer/worklist e-graph port by an Opus subagent, up to 1.09M nodes) derived only $\mu z.\,M_2\,x\,z\,z = x$ and stopped short of $a_3 = x, a_4 = x$, matching the Strahler + 1 rank-2 ceiling.
- **Takeaway for $n = 4$:** Unlike $n = 3$, any generic-$f$ witness on the balanced $k = 8$ tree must either have **simultaneous depth $\ge 3$** across the bridge components without a rigid top-level-$w$ endpoint, or use a **balanced rank-3 lemma tree** `((B E B) E (B E B))` over non-generic contexts (mixing both arguments / nested $\mu$). Whether 5-permutability is inconsistent or consistent with $\lambda\beta$ remains open.

---

## 4. Retained Artifacts in This Repository

To keep the repository focused on general-$n$ tools while preserving the provenance of the 4-permutability breakthrough, the 15 campaign conversation logs are archived in `notes/campaign_2026-11-29/`, and the reusable general-$n$ scripts are consolidated in `scripts/mu_search/` (see `scripts/mu_search/README.md` for replication commands):

- `theories/Inconsistency_N3.v` — axiom-free Rocq 9.1.1 proof of `hm3_rfd` and `hm3_inconsistent`.
- `notes/campaign_2026-11-29/` — chronological archive of the Nov 29 – Dec 1 multi-agent campaign trace.
- `scripts/mu_search/hm_core.c`, `termstore.py`, `mitm_bekic.py`, `lemma_tree_search.py` — C-accelerated hash-consed $\mathsf{HM}_n$ normalizer, exact inverse-image meet-in-the-middle Bekić synthesizer (replicates $n = 1, 2, 3$ end-to-end in Rocq in ~0.5 s), and linear-memory balanced E-tree lemma search.
- `scripts/mu_search/egraph_fast.py`, `egraph_fast_explain.py`, `egraph_fast_proofcheck.py`, `egraph_lemmas.py`, `check_bekic_rfd.py`, `gen_rocq.py`, `fof_partial.py` — fast $\mathsf{HM}_n^\mu$ e-graph, independent proof checker, generalized Rocq proof generator, and Vampire FOF partial-model harness.
- `scripts/mu_search/pfp.py`, `rcount.py`, `rcount_paths.py`, `rcount_strahler.py`, `rcount_param2.py`, `rcount_param_formula.py` — free fixpoint-existence algebra and exact 2-valued BFS verification of the Strahler $+2$ and Strahler $+1$ bounds.
- `scripts/mu_search/pinned_subalg.py`, `model_csp.py`, `cube_sat.py`, `cube_cegar.py`, `hm3_*`, `hm4_*` — Vampire finite non-3/4-permutable $\mathsf{HM}_n$ countermodels and model-level obstruction checkers.
