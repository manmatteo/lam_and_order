# Lambda calculus and order incompleteness

This repository contains various tools for studying the problem of order
incompleteness of the lambda calculus.  The problem of order incompleteness
amounts to studying whether some sets of equations (Mal'cev condition) are
consistent with the theory of the lambda calculus.

## Status (December 2026 update — Order 3 / 4-permutability refuted)

A multi-agent campaign (Gemini + Claude Opus, 29 Nov – 1 Dec 2026; see
`notes/N3_PROOF_AND_METHODOLOGY.md` for a self-contained mathematical &
methodological walkthrough and `notes/SUMMARY_2026-12-01_N3_AND_N4.md` for the
full provenance and $n = 4$ status) resolved the **order-3 (4-permutability)**
case and sharpened the frontier for **$n \ge 4$ (5-permutability)**:

1. **Order-3 Hagemann–Mitschke (4-permutability) is INCONSISTENT with $\lambda\beta$ (`theories/Inconsistency_N3.v`).**
   - Discovered and formalized by Gemini (building on Opus's pure-unfolding
     strictness barrier and depth-2 Bekić search setup), and independently
     verified by Opus by hand, in Rocq 9.1.1 (`Print Assumptions hm3_inconsistent`:
     `Closed under the global context`), and via an independent e-graph check.
   - Proves Residual-Free Diagonal (`hm3_rfd`: $\mu w.\,f\,w\,w = \mu w.\,f\,(\mu u.\,f\,u\,u)\,w$)
     for generic $f$ via a 4-component, depth-2 hybrid (`unfold`–`Y_ext`–`unfold`)
     Bekić system over the sound $(S, K, Y, Y_{\text{ext}})$ $\lambda\beta$-theory
     interface, and derives total collapse (`hm3_inconsistent`).
   - Extends Plotkin–Simpson (2-permutability) and Plotkin–Selinger (3-permutability,
     Selinger TCS 2003) to **4-permutability**; the open frontier for
     order-incompleteness now starts at **$n = 4$ (5-permutability)**.
2. **Structural bounds & $n = 4$ status (`notes/SUMMARY_2026-12-01_N3_AND_N4.md`, `scripts/mu_search/`).**
   - Free stage-wise construction (`pfp.py`, Opus) shows non-uniform fixpoint
     existence is compatible with $\mathsf{HM}_n$ for every $n \ge 1$ (refutations
     must use the uniformity of $\mu$).
   - Exact Strahler $+2$ lower bound for generic-$f$ hybrid Bekić trees
     (Gemini & Opus, `rcount_strahler.py`): order $n$ requires at least
     $k \ge 2^{n-1}$ components and $m \ge 2^{n-2}-1$ `mu_ext` links ($k=4$
     tight for $n=3$; balanced $k=8$ minimal for $n=4$). Parameter / instantiated-$f$
     systems obey Strahler $+1$ (`rcount_param2.py`).
   - Searches for $n = 4$ on the balanced $k = 8$ tree remain inconclusive: the
     topology survives model-level CSP / 3-point CEGAR / product-algebra tests,
     while depth-2, rigid top-level-$w$, and sequential lemma-chaining searches
     find no witness.
   - **Order-4 / 5-permutability ($T_5$) ladder progress (`theories/HM4_Ladder.v`, axiom-free in Rocq 9.1.1):**
     Mechanizes Nino Salibra's diagonal monoid $\mathbb{D}$, Twisted Diagonal Theorem,
     unital ladder, and Theorem 5 ($\mu h = a$ for all $h \in \mathbb{D}$ in $T_5$),
     together with a new 4-component compound-first-argument witness (`hm4_phi3_in_D`)
     proving $\varphi_3 \in \mathbb{D}$ and closing the last remaining chain link **$P(3)$**
     (`hm4_link_P3`, `hm4_a4_eq`: $\mu z.\,M_3\,a\,a\,z = \mu z.\,M_4\,a\,z\,z = a$).
     Every link $P(1), P(2), P(3)$ of the $T_5$ chain is now mechanized, reducing
     5-permutability inconsistency to the single final diagonal $\mu y.\mu z.\,M_4\,a\,y\,z = a$.
     Also proves `iter_phi_unital`: every iterate $\varphi_{k-1}^m$ ($m \ge 1$) is unital in $T_{k+1}$.
3. **Replicating $n = 1, 2, 3$ & general-$n$ toolkit (`scripts/mu_search/README.md`, `notes/campaign_2026-11-29/`).**
   - `python3 scripts/mu_search/mitm_bekic.py --replicate` synthesizes fresh
     hybrid Bekić refutations for $n = 1, 2, 3$ from scratch via C-accelerated
     exact inverse-image meet-in-the-middle (`hm_core.c`, `termstore.py`),
     verifies them in `egraph_fast.py` (with $n+1$ negative controls), and
     emits/compiles standalone axiom-free Rocq 9.1.1 proofs in ~0.5 s.
   - `notes/campaign_2026-11-29/` preserves the verbatim chronological trace
     of the Nov 29 – Dec 1 multi-agent campaign.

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
