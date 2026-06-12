Require Import ApplicativeInfiniteModel ApplicativePolinCombinators.
Require Import ApplicativeCollapse ApplicativeSignedSKSafeBoundary.

(* =========================================================================
   Frontier summary for the Polin + SK exploration.

   RESOLVED (June 2026): the question below has a NEGATIVE answer.
   ApplicativePolinInconsistency.v proves no_nontrivial_polin_sk_model:
   every model of applicative_polin_sk_axioms is trivial, via a fixpoint
   obstruction (Y gives fixpoints to the derived ∼ and ¬, and the Polin
   identities collapse any algebra in which both have fixpoints).

   Original live question:
     Does there exist a nontrivial model of applicative_polin_sk_axioms?

   Settled facts already formalized in this repository:

   1. Bare Polin has an infinite nontrivial model.
      - stream_model_axioms
      - stream_infinite
      - stream_nontrivial

   2. Every finite Polin model is trivial.
      - finite_model_singleton
      - no_nontrivial_finite_model

   3. The stream model cannot realize the S combinator.
      - stream_no_s_comb_via_generic_interface

   4. The signed hybrid boundary model gets part of the way toward SK.
      - hybrid_app_gives_polin
      - hybrid_app_k_law
      - hybrid_app_s_law_on_ctrl_free

   So the remaining frontier is the infinite case: either construct a
   nontrivial infinite model of applicative_polin_sk_axioms, or prove that
   every infinite Polin model still fails the full S law.

   This file intentionally adds no new mathematics.  It collects the current
   frontier under short names so the active results are easy to find.
   ========================================================================= *)

Definition frontier_finite_models_singleton := @finite_model_singleton.

Definition frontier_no_nontrivial_finite_model := @no_nontrivial_finite_model.

Definition frontier_stream_polin := stream_model_axioms.

Definition frontier_stream_infinite := stream_infinite.

Definition frontier_stream_nontrivial := stream_nontrivial.

Definition frontier_stream_no_s := stream_no_s_comb_via_generic_interface.

Definition frontier_hybrid_polin := hybrid_app_gives_polin.

Definition frontier_hybrid_k := hybrid_app_k_law.

Definition frontier_hybrid_s_ctrl_free := hybrid_app_s_law_on_ctrl_free.