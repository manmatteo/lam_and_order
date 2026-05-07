(* A bridge from domain-style representability obligations to applicative
   Polin models.

   This file does not build a concrete graph/domain model yet. Instead it
   isolates the exact obligations such a model must satisfy:
   - an ambient applicative structure,
   - representable Boolean operations (join, constant top via sim, neg),
   - Boolean-algebra laws for those represented operations,
   - optional S/K combinators.

   Any future Scott/graph-style construction only needs to instantiate this
   interface to obtain the applicative Polin axioms and the combinator laws. *)

Require Import ApplicativeInfiniteModel ApplicativePolinCombinators.

Section GraphDomainBridge.

Context {U : Type}.
Context (app0 : U -> U -> U).
Context (join_op : U -> U -> U).
Context (neg_op : U -> U).
Context (zero0 top0 join0 neg0 sim0 : U).

Definition meet_op (x y : U) : U := neg_op (join_op (neg_op x) (neg_op y)).

Record boolean_domain_laws : Prop := {
  domain_join_assoc : forall x y z,
    join_op (join_op x y) z = join_op x (join_op y z);
  domain_join_comm : forall x y,
    join_op x y = join_op y x;
  domain_join_idem : forall x,
    join_op x x = x;
  domain_join_zero : forall x,
    join_op zero0 x = x;
  domain_join_top : forall x,
    join_op x top0 = top0;
  domain_join_compl : forall x,
    join_op x (neg_op x) = top0;
  domain_neg_invol : forall x,
    neg_op (neg_op x) = x;
  domain_neg_top : neg_op top0 = zero0;
  domain_join_absorb : forall x y,
    join_op x (meet_op x y) = x;
  domain_join_meet_distr : forall x y z,
    join_op x (meet_op y z) = meet_op (join_op x y) (join_op x z)
}.

Record representable_boolean_ops : Prop := {
  domain_join_code : forall x y,
    app0 (app0 join0 x) y = join_op x y;
  domain_sim_code : forall x,
    app0 sim0 x = top0;
  domain_neg_code : forall x,
    app0 neg0 x = neg_op x
}.

Theorem represented_boolean_domain_gives_polin :
  boolean_domain_laws ->
  representable_boolean_ops ->
  applicative_polin_axioms U app0 join0 neg0 sim0 zero0.
Proof.
  intros Hbool Hrepr.
  destruct Hbool as
    [Hassoc Hcomm Hid Hzero Htop Hcompl Hninvol Hnegtop Habsorb Hdistr].
  destruct Hrepr as [Hjoin Hsim Hneg].
  constructor; intros.
  - unfold derived_join.
    rewrite !Hjoin.
    apply Hassoc.
  - unfold derived_join.
    rewrite !Hjoin.
    apply Hcomm.
  - unfold derived_join.
    rewrite !Hjoin.
    apply Hid.
  - unfold derived_join.
    rewrite !Hjoin.
    apply Hzero.
  - unfold derived_join, derived_sim.
    rewrite Hjoin.
    rewrite !Hsim.
    apply Htop.
  - unfold derived_sim.
    rewrite !Hsim.
    reflexivity.
  - unfold derived_join, derived_sim.
    rewrite !Hjoin.
    rewrite !Hsim.
    apply Htop.
  - unfold derived_join, derived_sim.
    rewrite !Hjoin.
    rewrite !Hsim.
    apply Htop.
  - unfold derived_join, derived_sim.
    rewrite Hjoin.
    rewrite !Hsim.
    apply Htop.
  - unfold derived_join, derived_sim.
    rewrite Hjoin.
    rewrite !Hsim.
    apply Htop.
  - unfold derived_sim, derived_neg.
    rewrite !Hsim.
    reflexivity.
  - unfold derived_join, derived_sim, derived_neg.
    rewrite Hjoin.
    rewrite Hneg.
    rewrite !Hsim.
    apply Hcompl.
  - unfold derived_join, derived_sim, derived_neg.
    rewrite !Hjoin.
    rewrite !Hneg.
    rewrite !Hsim.
    rewrite Hnegtop.
    replace (join_op (neg_op x) zero0) with (neg_op x).
    replace (neg_op (join_op x y)) with (meet_op (neg_op x) (neg_op y)).
    + apply Habsorb.
    + unfold meet_op.
      rewrite !Hninvol.
      reflexivity.
    + symmetry.
      rewrite Hcomm.
      apply Hzero.
  - unfold derived_neg.
    rewrite !Hneg.
    apply Hninvol.
  - unfold derived_join, derived_neg, meet_op.
    rewrite Hjoin.
    rewrite !Hneg.
    rewrite !Hjoin.
    change (join_op x (meet_op y z) = meet_op (join_op x y) (join_op x z)).
    apply Hdistr.
  - unfold derived_join, derived_sim, derived_neg.
    rewrite !Hjoin.
    rewrite !Hneg.
    rewrite !Hsim.
    rewrite !Hnegtop.
    rewrite Hzero.
    reflexivity.
  - unfold derived_join, derived_sim, derived_neg.
    rewrite !Hjoin.
    rewrite Hneg.
    rewrite !Hsim.
    rewrite Hnegtop.
    rewrite Hcomm.
    rewrite Hzero.
    reflexivity.
Qed.

Record graph_domain_presentation : Prop := {
  graph_domain_boolean : boolean_domain_laws;
  graph_domain_codes : representable_boolean_ops
}.

Theorem graph_domain_presentation_gives_polin :
  graph_domain_presentation ->
  applicative_polin_axioms U app0 join0 neg0 sim0 zero0.
Proof.
  intro H.
  destruct H as [Hbool Hrepr].
  exact (represented_boolean_domain_gives_polin Hbool Hrepr).
Qed.

Section WithCombinators.

Context (s0 k0 : U).

Record graph_domain_sk_presentation : Prop := {
  graph_domain_sk_boolean : boolean_domain_laws;
  graph_domain_sk_codes : representable_boolean_ops;
  graph_domain_sk_s : s_comb_law_at app0 s0;
  graph_domain_sk_k : k_comb_law_at app0 k0
}.

Theorem graph_domain_sk_presentation_gives_polin_sk :
  graph_domain_sk_presentation ->
  applicative_polin_sk_axioms U app0 join0 neg0 sim0 zero0 s0 k0.
Proof.
  intro H.
  destruct H as [Hbool Hrepr Hs Hk].
  constructor.
  - exact (represented_boolean_domain_gives_polin Hbool Hrepr).
  - exact Hs.
  - exact Hk.
Qed.

End WithCombinators.

End GraphDomainBridge.