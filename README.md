# Lambda calculus and order incompleteness

This repository contains various tools for studying the problem of order
incompleteness of the lambda calculus.  The problem of order incompleteness
amounts to studying whether some sets of equations (Mal'cev condition) are
consistent with the theory of the lambda calculus.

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
   (M₁…Mₙ).  Plotkin–Simpson proved inconsistency for 1 operator and
   Plotkin–Selinger for 2 operators (Selinger, TCS 2003); the case of 3
   operators (= 4-permutability) is open.  Several documents in the repo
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

A formalization of the incoherence of 2-permutability (Mal'cev set of order 1)
and 3-permutability (Mal'cev set of order 2) in the Rocq proof assistant. Human
made with AI assistance.
In addition, various incomplete, AI-generated attempts at proving inconsistency
of 4-permutability and 5-permutability are present.

### lean

Partial, AI-generated ports of the Rocq axiomatization (same definability
caveats as `theories/Common.v`).  Not authoritative.
