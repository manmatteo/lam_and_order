(* Abstract bridge and generic obstructions for applicative Boolean models.

   This file has two roles:
   - positive bridge theorems: once an application represents join/sim/neg and
     the represented operations satisfy Boolean-domain laws, the applicative
     Polin axioms follow, with an optional SK layer;
   - negative bridge theorems: if an application is monotone in its right
     argument for the Boolean order, then any represented negation collapses
     top and zero.

   Ruled-out concrete routes should now reduce to short instantiations of the
   negative theorems in this file. *)

Require Import ApplicativeInfiniteModel ApplicativePolinCombinators ApplicativeCollapse.

Section GraphDomainBridge.

Context {U : Type}.
Context (app0 : U -> U -> U).
Context (join_op : U -> U -> U).
Context (neg_op : U -> U).
Context (zero0 top0 join0 neg0 sim0 : U).

Definition meet_op (x y : U) : U := neg_op (join_op (neg_op x) (neg_op y)).

Definition domain_le (x y : U) : Prop := join_op x y = y.

Definition unary_monotone (f : U -> U) : Prop :=
  forall x y, domain_le x y -> domain_le (f x) (f y).

Definition unary_antitone (f : U -> U) : Prop :=
  forall x y, domain_le x y -> domain_le (f y) (f x).

Definition coded_unary_monotone (u : U) : Prop := unary_monotone (fun x => app0 u x).

Definition app_right_monotone : Prop := forall u, coded_unary_monotone u.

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

Definition row_code (u : U) : Prop :=
  exists c, forall y, app0 u y = app0 (app0 join0 c) y.

Definition row_code_closed_under_right_application : Prop :=
  forall u a,
    row_code u ->
    row_code (app0 u a).

Lemma row_code_extensional :
  forall u v,
    (forall y, app0 u y = app0 v y) ->
    row_code v ->
    row_code u.
Proof.
  intros u v Huv [c Hc].
  exists c.
  intro y.
  rewrite Huv.
  apply Hc.
Qed.

Lemma domain_join_zero_right :
  boolean_domain_laws ->
  forall x, join_op x zero0 = x.
Proof.
  intros Hbool x.
  destruct Hbool as [_ Hcomm _ Hzero _ _ _ _ _ _].
  rewrite Hcomm.
  apply Hzero.
Qed.

Lemma domain_meet_top :
  boolean_domain_laws ->
  forall x, meet_op top0 x = x.
Proof.
  intros Hbool x.
  destruct Hbool as [_ _ _ Hzero _ _ Hninvol Hnegtop _ _].
  unfold meet_op.
  rewrite Hnegtop.
  rewrite Hzero.
  apply Hninvol.
Qed.

Lemma domain_neg_zero :
  boolean_domain_laws ->
  neg_op zero0 = top0.
Proof.
  intros Hbool.
  destruct Hbool as [_ _ _ _ _ _ Hninvol Hnegtop _ _].
  rewrite <- Hnegtop.
  apply Hninvol.
Qed.

Lemma domain_le_refl :
  boolean_domain_laws ->
  forall x, domain_le x x.
Proof.
  intros Hbool x.
  unfold domain_le.
  destruct Hbool as [_ _ Hid _ _ _ _ _ _ _].
  apply Hid.
Qed.

Lemma domain_le_trans :
  boolean_domain_laws ->
  forall x y z,
    domain_le x y ->
    domain_le y z ->
    domain_le x z.
Proof.
  intros Hbool x y z Hxy Hyz.
  unfold domain_le in *.
  destruct Hbool as [Hassoc _ _ _ _ _ _ _ _ _].
  rewrite <- Hyz.
  rewrite <- Hassoc.
  rewrite Hxy.
  reflexivity.
Qed.

Theorem domain_neg_antitone :
  boolean_domain_laws ->
  unary_antitone neg_op.
Proof.
  intros Hbool x y Hxy.
  unfold unary_antitone, domain_le in *.
  pose proof Hbool as Hb.
  destruct Hb as [Hassoc Hcomm _ Hzero Htop Hcompl Hninvol Hnegtop _ Hdistr].
  assert (Hjoin_compl : join_op (neg_op x) y = top0).
  {
    rewrite <- Hxy.
    rewrite <- Hassoc.
    rewrite (Hcomm (neg_op x) x).
    rewrite Hcompl.
    rewrite Hcomm.
    apply Htop.
  }
  assert (Hmeet_zero : meet_op x (neg_op y) = zero0).
  {
    unfold meet_op.
    rewrite Hninvol.
    rewrite Hjoin_compl.
    apply Hnegtop.
  }
  pose proof (Hdistr (neg_op x) x (neg_op y)) as Hd.
  rewrite Hmeet_zero in Hd.
  rewrite (domain_join_zero_right Hbool (neg_op x)) in Hd.
  rewrite (Hcomm (neg_op x) x) in Hd.
  rewrite Hcompl in Hd.
  rewrite (domain_meet_top Hbool (join_op (neg_op x) (neg_op y))) in Hd.
  rewrite Hcomm.
  symmetry.
  exact Hd.
Qed.

Theorem monotone_neg_forces_collapse :
  boolean_domain_laws ->
  unary_monotone neg_op ->
  top0 = zero0.
Proof.
  intros Hbool Hmono.
  pose proof Hbool as Hb.
  destruct Hb as [_ _ _ Hzero _ _ _ Hnegtop _ _].
  assert (Hzt : domain_le zero0 top0).
  {
    unfold domain_le.
    apply Hzero.
  }
  specialize (Hmono zero0 top0 Hzt).
  unfold domain_le in Hmono.
  rewrite (domain_neg_zero Hbool) in Hmono.
  rewrite Hnegtop in Hmono.
  rewrite (domain_join_zero_right Hbool top0) in Hmono.
  exact Hmono.
Qed.

Theorem monotone_neg_code_forces_collapse :
  boolean_domain_laws ->
  representable_boolean_ops ->
  coded_unary_monotone neg0 ->
  top0 = zero0.
Proof.
  intros Hbool Hrepr Hmono.
  apply (monotone_neg_forces_collapse Hbool).
  intros x y Hxy.
  unfold coded_unary_monotone, unary_monotone in Hmono.
  specialize (Hmono x y Hxy).
  destruct Hrepr as [_ _ Hneg].
  unfold domain_le in *.
  rewrite !Hneg in Hmono.
  exact Hmono.
Qed.

Theorem right_monotone_boolean_codes_forces_collapse :
  boolean_domain_laws ->
  representable_boolean_ops ->
  app_right_monotone ->
  top0 = zero0.
Proof.
  intros Hbool Hrepr Happ.
  apply (monotone_neg_code_forces_collapse Hbool Hrepr).
  apply Happ.
Qed.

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

Theorem right_monotone_graph_domain_presentation_forces_collapse :
  graph_domain_presentation ->
  app_right_monotone ->
  top0 = zero0.
Proof.
  intros Hpres Happ.
  destruct Hpres as [Hbool Hrepr].
  exact (right_monotone_boolean_codes_forces_collapse Hbool Hrepr Happ).
Qed.

Theorem graph_domain_presentation_sim_row_representable :
  graph_domain_presentation ->
  exists s, forall y, app0 sim0 y = app0 (app0 join0 s) y.
Proof.
  intros [Hbool Hrepr].
  exists top0.
  intro y.
  destruct Hbool as [_ Hcomm _ _ Htop _ _ _ _ _].
  destruct Hrepr as [Hjoin Hsim _].
  rewrite Hsim.
  rewrite Hjoin.
  rewrite Hcomm.
  symmetry.
  apply Htop.
Qed.

Theorem neg_row_graph_domain_presentation_forces_collapse :
  graph_domain_presentation ->
  (exists n, forall y, app0 neg0 y = app0 (app0 join0 n) y) ->
  top0 = zero0.
Proof.
  intros Hpres Hnegrow.
  destruct Hpres as [Hbool Hrepr].
  destruct (represented_boolean_domain_gives_polin Hbool Hrepr) as
    [Hs1 Hs2 Hs3 Hs4 Hs5 _ _ _ _ _ _ Hi2 _ Hi4 _ _ _].
  assert (Hgraph : graph_domain_presentation).
  {
    constructor.
    - exact Hbool.
    - exact Hrepr.
  }
  pose proof (graph_domain_presentation_sim_row_representable Hgraph) as Hsimrow.
  exact (@collapse_from_neg_sim_rows
           U app0 join0 neg0 sim0 zero0
           Hs1 Hs2 Hs3 Hs4 Hs5 Hi2 Hi4
           Hnegrow Hsimrow top0).
Qed.

Section WithCombinators.

Context (s0 k0 : U).

Definition join_id0 : U := app0 join0 zero0.

Definition sk_negator0 : U := app0 (app0 s0 (app0 k0 neg0)) join_id0.

Definition row_code_closed_under_s_comb : Prop :=
  forall u v,
    row_code u ->
    row_code v ->
    row_code (app0 (app0 s0 u) v).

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

Theorem right_monotone_graph_domain_sk_presentation_forces_collapse :
  graph_domain_sk_presentation ->
  app_right_monotone ->
  top0 = zero0.
Proof.
  intros Hpres Happ.
  destruct Hpres as [Hbool Hrepr _ _].
  exact (right_monotone_boolean_codes_forces_collapse Hbool Hrepr Happ).
Qed.

Theorem neg_row_graph_domain_sk_presentation_forces_collapse :
  graph_domain_sk_presentation ->
  (exists n, forall y, app0 neg0 y = app0 (app0 join0 n) y) ->
  top0 = zero0.
Proof.
  intros Hpres Hnegrow.
  destruct Hpres as [Hbool Hrepr _ _].
  assert (Hgraph : graph_domain_presentation).
  {
    constructor.
    - exact Hbool.
    - exact Hrepr.
  }
  exact (neg_row_graph_domain_presentation_forces_collapse Hgraph Hnegrow).
Qed.

Lemma join_id0_spec :
  graph_domain_sk_presentation ->
  forall y, app0 join_id0 y = y.
Proof.
  intros [Hbool Hrepr _ _] y.
  unfold join_id0.
  destruct Hbool as [_ _ _ Hzero _ _ _ _ _ _].
  destruct Hrepr as [Hjoin _ _].
  rewrite Hjoin.
  apply Hzero.
Qed.

Lemma sk_negator0_spec :
  graph_domain_sk_presentation ->
  forall y, app0 sk_negator0 y = app0 neg0 y.
Proof.
  intros Hpres y.
  destruct Hpres as [Hbool Hrepr Hs Hk].
  unfold sk_negator0.
  rewrite Hs.
  rewrite Hk.
  rewrite (join_id0_spec
             {| graph_domain_sk_boolean := Hbool;
                graph_domain_sk_codes := Hrepr;
                graph_domain_sk_s := Hs;
                graph_domain_sk_k := Hk |}
             y).
  reflexivity.
Qed.

Theorem sk_negator_row_iff_neg_row :
  graph_domain_sk_presentation ->
  row_code sk_negator0 <->
  (exists n, forall y, app0 neg0 y = app0 (app0 join0 n) y).
Proof.
  intro Hpres.
  split.
  - intros [n Hn].
    exists n.
    intro y.
    rewrite <- (sk_negator0_spec Hpres y).
    apply Hn.
  - intros [n Hn].
    exists n.
    intro y.
    rewrite sk_negator0_spec with (y := y); [apply Hn | exact Hpres].
Qed.

Theorem sk_negator_row_forces_collapse :
  graph_domain_sk_presentation ->
  row_code sk_negator0 ->
  top0 = zero0.
Proof.
  intros Hpres Hrow.
  apply neg_row_graph_domain_sk_presentation_forces_collapse.
  - exact Hpres.
  - apply (proj1 (sk_negator_row_iff_neg_row Hpres)).
    exact Hrow.
Qed.

Theorem sk_row_closure_and_constant_neg_force_collapse :
  graph_domain_sk_presentation ->
  row_code_closed_under_s_comb ->
  row_code (app0 k0 neg0) ->
  top0 = zero0.
Proof.
  intros Hpres Hsclosed Hconstneg.
  apply sk_negator_row_forces_collapse.
  - exact Hpres.
  - assert (Hid_row : row_code join_id0).
    {
      exists zero0.
      intro y.
      unfold join_id0.
      reflexivity.
    }
    unfold sk_negator0.
    apply Hsclosed.
    + exact Hconstneg.
    + exact Hid_row.
Qed.

Theorem sk_codes_in_row_image_and_right_application_closure_force_collapse :
  graph_domain_sk_presentation ->
  row_code_closed_under_right_application ->
  row_code s0 ->
  row_code k0 ->
  top0 = zero0.
Proof.
  intros Hpres Happ Hsrow Hkrow.
  eapply sk_row_closure_and_constant_neg_force_collapse.
  - exact Hpres.
  - intros u v _ _.
    apply (Happ (app0 s0 u) v).
    apply (Happ s0 u).
    exact Hsrow.
  - apply (Happ k0 neg0).
    exact Hkrow.
Qed.

End WithCombinators.

End GraphDomainBridge.