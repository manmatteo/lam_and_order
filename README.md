# Lambda calculus and order incompleteness

This repository contains various tools for studying the problem of order
incompleteness of the lambda calculus.  The problem of order incompleteness
amounts to studying whether some sets of equations (Mal'cev condition) are
consistent with the theory of the lambda calculus.

## Status (December 2026 — ALL $n$-permutability varieties refuted in Rocq 9.1.1)

**Main result (`theories/Inconsistency_AllN.v`, axiom-free in Rocq 9.1.1; mathematical walkthrough in `notes/ALL_N_INCONSISTENCY_PROOF.md`):**
**Every order-$n$ Hagemann–Mitschke chain ($(n+1)$-permutability, for ALL $n \ge 1$) is INCONSISTENT with every non-trivial untyped $\lambda\beta$-theory** (and every model of $S, K, Y, Y_{\text{ext}}$):

- **`theories/Inconsistency_AllN.v`** — Formally proves `hm_all_n_rfd` ($\forall n \ge 2,\; \mathsf{HM}_n \implies \forall f,\; \mu w.\,f\,w\,w = \mu w.\,f\,(\mu u.\,f\,u\,u)\,w$) and `hm_all_n_inconsistent` ($\forall n \ge 1,\; \mathsf{HM}_n \implies \forall x\, y,\, x = y$).
  - Uses an explicit inductive binary-tree doubling construction of $2^{n-1}$-component balanced hybrid Bekić mutual fixpoints encoded via Church pairs (`Pair`, `Fst`, `Snd`) and a single `Y`, matching the Strahler $+2$ lower bound $k = 2^{n-1}$ tightly for every $n \ge 1$.
  - Given the interior-only $k$-component system $W^{(n-1)}$ with $m = 2^{n-2}$ (using neither $M_1(x,y,y)=x$ nor $M_{n-1}(x,x,y)=y$ on interior links), the doubling step $n-1 \to n$ substitutes $\tau(x) = \sigma^m(x)$ ($\sigma(x)=M_2(x,d,d)$) into the left half with head bridge $H_m(w,a_1,d)$ and wraps the $+1$-shifted right half in $m$ layers of $M_n(\tau(a_1), \varphi_{n-1}^{r-1}(\tau(a_1), Y_j), T^{(r-1)}_j)$, proving $W^{(n)}$ with $2k$ components and $2m$ layers.
  - `Print Assumptions hm_all_n_rfd` and `Print Assumptions hm_all_n_inconsistent` both report `Closed under the global context` (0 axioms, 0 warnings).
- **`theories/Inconsistency_N4.v`** — Standalone 8-component balanced `((UEU)E(UEU))` refutation of **order 4 / 5-permutability ($T_5$)** built by applying the doubling step directly to `hm4_phi3_in_D` (`HM4_Ladder.v`) and its mirror (`Print Assumptions hm4_inconsistent`: `Closed under the global context`).
- **`theories/HM4_Ladder.v`** — Axiom-free mechanization of Nino Salibra's diagonal monoid $\mathbb{D}$, Twisted Diagonal Theorem, unital ladder, and Theorem 5 for $T_5$, plus our 4-component compound-first-argument witness `hm4_phi3_in_D` ($\varphi_3 \in \mathbb{D}$) closing $P(3)$ (`hm4_link_P3`, `hm4_a4_eq`) and general-$n$ `iter_phi_unital`.
- **`theories/Inconsistency_N3.v`** — Standalone 4-component depth-2 refutation of **order 3 / 4-permutability ($T_4$)** (`Print Assumptions hm3_inconsistent`: `Closed under the global context`).
- **Executable general-$n$ tools (`scripts/mu_search/README.md`):**
  - `python3 scripts/mu_search/inductive_bekic.py --check 2 3 4 5 6 7 8 9 10` constructs and verifies the exact $2^{n-1}$-component DAG witnesses in free $\mathsf{HM}_n$ (with $\mathsf{HM}_{n+1}$ negative controls) up to $n = 10$ ($k = 512$, 11-permutability) in ~0.25 s, and `--n N --rocq OUT.v` emits and compiles standalone Rocq proofs.
  - `python3 scripts/mu_search/mitm_bekic.py --replicate` synthesizes fresh hybrid Bekić refutations for $n = 1, 2, 3$ from scratch via C-accelerated exact inverse-image meet-in-the-middle (`hm_core.c`, `termstore.py`) in ~0.5 s.
  - `notes/campaign_2026-11-29/`, `notes/N3_PROOF_AND_METHODOLOGY.md`, and `notes/SUMMARY_2026-12-01_N3_AND_N4.md` preserve the campaign provenance, free stage-wise fixpoint model (`pfp.py`), and Strahler $+2$ lower bound ($k \ge 2^{n-1}$).

## Status (November 2026 update)

A follow-up audit and formalization (see `notes/REVIEW_2026-11-29.md` and
`theories/HM_Mu_Results.v`, all axiom-free in Rocq 9.1.1) established:

1. **The June 2026 `ChainFromSelectors` / `T3` program is closed (inconsistent).**
   Setting `M1 := λxyz.x` in the order-3 chain produced `(A) m2 x y y = x`,
   `(C) m2 x x y = m3 x y y`, `(B) m3 x x y = y`, which is **literally the
   order-2 chain** (3-permutability) on `(m2, m3)`.  Both
   `theories/SelectorTheoryDerivations.v` (`d3_eq`, `T3_inconsistent`) and
   `theories/HM_Mu_Results.v` (`hm2_inconsistent`, `selector_T3_d3_equals_x`)
   prove `d3 x = x` and total collapse of `T3`.  Stage R (`T2 = λβ + (B)+(C)`)
   remains a verified confluence/consistency theorem for two thirds of the
   *order-2* chain, but `T2 + (A)` is inconsistent.

2. **Sound, axiom-free repair of `Common.v` (`theories/HM_Mu_Results.v`).**
   Replaces the inconsistent `Common.v` axioms (`AxiomAudit.v`) with a strictly
   consistent internal `(S, K, Y, Y_ext)` $\lambda\beta$-theory interface
   (modeled by every $\lambda\beta$-theory via `Y f := Y_Curry(\x. f x)` and
   the $\xi$-rule) and derives Bekić mutual fixpoints from `S, K, Y_law` alone.
   Re-proves `hm1_inconsistent` and `hm2_inconsistent` soundly (`Print
   Assumptions`: closed under the global context).

3. **Universal Conway / Diagonal No-Go (`diagonal_kills_all_hm`).**
   For *every* $n \ge 1$, an order-$n$ HM chain + the Diagonal Identity
   `μx. f x x = μy. μz. f y z` forces triviality, extending `HMUnorderable.v`
   from ordered models to all Conway / Bekić / Böhm-tree-extensional models
   (even order-free).

4. **Genuine 4-permutability with one selector, new order-3 laws, and sharper no-gos.**
   - Self-dual order-3 reduction (`self_dual_is_order3_chain`):
     `M1 x y y = x`, `M1 x x y = M2 x y y`, `M2 x y z = M2 z y x` (strictly
     4-permutable, single selector).  Its base `T0 = λβ + (2)+(E)` is
     semisensible, Church–Rosser modulo `(E)`, and passes operational
     definiteness — yet Jacopini–Kuper proof-substitutability still fails via
     an explicit counterexample (`F1 = λp. p A A`, `F2 = λp. M2 A (p I K) A`),
     closing standard J–K for *every* $n \ge 3$.
   - Machine-checked order-3 laws: `hm3_M1_xzx`, `hm3_M3_xzx`, higher-power
     collapse `hm3_h_power_collapse` (`μz. h_x^k(z) = x` for all $k \ge 2$,
     where `h_x(z) := M3 x z z`), and residual rolling rules
     (`hm3_residual_rolling_1`, `hm3_residual_rolling_2`).
   - Four structural obstructions on pure $\mathsf{HM}_3^\mu$: no finite models
     (Hobby–McKenzie TCT), no Conway models, no $f$-polymorphic mutual-fixpoint
     proof of the Diagonal Identity, and continuous piecewise-linear jump
     obstructions on $[0, 1]$ and $[0, \infty)$.

## Status (June 2026 review)

A full review of the repository (see `notes/REVIEW_2026-06-12.md`) established:

1. **The Polin + SK route is closed.**
   `theories/ApplicativePolinInconsistency.v` proves
   `no_nontrivial_polin_sk_model`: every model of the applicative Polin
   axioms together with the S and K laws is trivial (`Print Assumptions`:
   closed under the global context).  The mechanism is a fixpoint
   obstruction: Y manufactures fixpoints for the derived `∼` and `¬`, and
   the Polin identities collapse any algebra in which both have fixpoints.
   This answers the "live question" of `ApplicativePolinSKFrontier.v`
   negatively and subsumes the earlier finite-collapse and stream-model
   results.

2. **The axiom base of `theories/Common.v` is logically inconsistent.**
   `theories/AxiomAudit.v` derives `False` from `mutual_fixpoint_poly`
   (instantiate `X := bool`, `G := fun _ b => negb b`).  Until the axioms
   are restricted to a definable fragment, the Rocq theorems built on
   `Common.v` are formally vacuous.  The *mathematics* of the n=1, n=2 and
   n=3-spine proofs survives (they only use λ-definable instances, checked
   by hand), but the mechanization needs repair before it can be claimed.

3. **Unorderability is mechanized.**  `theories/HMUnorderable.v` proves
   that the order-3 chain makes every compatible quasiorder symmetric and
   every compatible partial order trivial.  Consequence: no ordered
   semantic universe (Scott domains, graph models, filter models, ...) can
   model the chain; a consistency proof must be essentially syntactic.

4. **Known landmines.**  `Inconsistency_N3_Nested.v` contains
   `diagonal_n3` as an `Admitted` lemma — that statement *is* the open
   problem; nothing may depend on it.  `nested_structure_preservation` is
   `Admitted` and false as stated.  The "nested approach" notes are
   unsound (they confuse syntactic term structure with semantic equality).

5. **An attack plan for the open case exists.**
   `theories/ChainFromSelectors.v` reduces the order-3 chain (with
   M1 := λxyz.x) to two selector equations on distinct heads plus a stuck
   bridge; `notes/N3_ATTACK_PLAN.md` develops a staged Jacopini–Kuper
   program (after Carraro–Salibra, LMCS 2013) whose completion would prove
   the chain consistent and hence resolve order-incompleteness positively.
   The keystone — confluence of a selector-conditional reduction — is open;
   the note also explains why the same technique provably dies for n ≤ 2
   (two selector patterns on a shared head) and why n = 3 escapes that
   obstruction.

6. **Numbering warning.**  In this repository "order n" = n operators
   (M₁…Mₙ).  Plotkin–Simpson proved inconsistency for 1 operator,
   Plotkin–Selinger for 2 operators (Selinger, TCS 2003), and
   `theories/Inconsistency_N3.v` (November 2026) now proves inconsistency for
   3 operators (= 4-permutability); the case of 4 operators (= 5-permutability)
   and higher remains open.  Several earlier documents in the repo
   mix this convention with permutability numbering; the paper draft's
   claims should be read with that in mind, and its §6 claim that CL
   inconsistency proofs "do not transfer" to λ is wrong in that direction
   (λβ proves every CL-derivable equation, so inconsistency transfers
   automatically; only consistency proofs do not transfer).

### lambda-machine 

This repository contains a prototype proof search engine programmed in lambda
prolog, that can check interactively or non interactively whether a given set
of equations and terms in the untyped lambda calculus is inconsistent.  It is
currently only partially complete: much stronger rewriting tools are needed to
advance to interesting proofs.

### notes

This is a folder for various notes left by AI agents, capturing their attempts
and all the accumulated insights.

### sources

TeX sources for relevant papers
- `n_sottrattivita` : a paper showing that n-substractivity (that is,
  permutability where one of the elements is the null elements) is coherent
  with the lambda calculus.

### paper

A final report, aimed at human consumption, describing the problem and the
results obtained.

### theories

Formalizations in the Rocq proof assistant of the incoherence of
2-permutability (order 1), 3-permutability (order 2), and now
4-permutability (order 3, `theories/Inconsistency_N3.v`, axiom-free), together
with the Polin+SK inconsistency proof, unorderability, and Stage R confluence.
Earlier incomplete AI-generated attempts (e.g. `Inconsistency_N3_Nested.v`)
remain for historical reference.

### lean

Partial, AI-generated ports of the Rocq axiomatization (same definability
caveats as `theories/Common.v`).  Not authoritative.
