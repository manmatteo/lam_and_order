(* Infinite model for the applicative Polin axioms.

   Carrier: bitstreams nat -> bool.

   The first few bits of the left argument determine how application acts:
   - 0** : row code for the binary join-semilattice operation
   - 10* : the distinguished constant join; app join x = row x
   - 110 : the distinguished constant sim;  app sim x = top
   - 111 : the distinguished constant neg;  app neg x = complement x

   The induced operation J x y := app (app join x) y is pointwise boolean or,
   sim is constantly top, and neg is pointwise complement. This yields an
   infinite nontrivial model of the applicative encoding.
*)

From Stdlib Require Import Bool.Bool Arith.PeanoNat Logic.FunctionalExtensionality.
Import BoolNotations.

Definition stream := nat -> bool.

Definition stream_ext : forall (f g : stream), (forall n, f n = g n) -> f = g :=
  functional_extensionality.

Definition infinite (A : Type) : Prop :=
  exists code : nat -> A, forall m n, code m = code n -> m = n.

Definition zero : stream := fun _ => false.
Definition top : stream := fun _ => true.

Definition join : stream :=
  fun n =>
    match n with
    | 0 => true
    | _ => false
    end.

Definition sim : stream :=
  fun n =>
    match n with
    | 0 => true
    | 1 => true
    | _ => false
    end.

Definition neg : stream :=
  fun n =>
    match n with
    | 0 => true
    | 1 => true
    | 2 => true
    | _ => false
    end.

Definition row (x : stream) : stream :=
  fun n =>
    match n with
    | 0 => false
    | S k => x k
    end.

Definition tail (x : stream) : stream := fun n => x (S n).

Definition join_op (x y : stream) : stream := fun n => x n || y n.
Definition neg_op (x : stream) : stream := fun n => negb (x n).

Definition app (a b : stream) : stream :=
  if a 0 then
    if a 1 then
      if a 2 then neg_op b else top
    else row b
  else join_op (tail a) b.

Definition J (x y : stream) : stream := app (app join x) y.
Definition sim_map (x : stream) : stream := app sim x.
Definition neg_map (x : stream) : stream := app neg x.

Definition derived_join {U : Type} (app0 : U -> U -> U) (join0 : U) (x y : U) : U :=
  app0 (app0 join0 x) y.

Definition derived_sim {U : Type} (app0 : U -> U -> U) (sim0 : U) (x : U) : U :=
  app0 sim0 x.

Definition derived_neg {U : Type} (app0 : U -> U -> U) (neg0 : U) (x : U) : U :=
  app0 neg0 x.

Record applicative_polin_axioms
    (U : Type) (app0 : U -> U -> U) (join0 neg0 sim0 zero0 : U) : Prop := {
  app_polin_s1 : forall x y z,
    derived_join app0 join0 (derived_join app0 join0 x y) z =
    derived_join app0 join0 x (derived_join app0 join0 y z);
  app_polin_s2 : forall x y,
    derived_join app0 join0 x y = derived_join app0 join0 y x;
  app_polin_s3 : forall x,
    derived_join app0 join0 x x = x;
  app_polin_s4 : forall x,
    derived_join app0 join0 zero0 x = x;
  app_polin_s5 : forall x,
    derived_join app0 join0 x (derived_sim app0 sim0 zero0) = derived_sim app0 sim0 zero0;
  app_polin_e1 : forall x,
    derived_sim app0 sim0 (derived_sim app0 sim0 (derived_sim app0 sim0 x)) =
    derived_sim app0 sim0 x;
  app_polin_e2 : forall x y,
    derived_join app0 join0 (derived_sim app0 sim0 (derived_sim app0 sim0 x))
                           (derived_sim app0 sim0 (derived_sim app0 sim0 y)) =
    derived_sim app0 sim0 (derived_sim app0 sim0 (derived_join app0 join0 x y));
  app_polin_e3 : forall x y,
    derived_join app0 join0 (derived_sim app0 sim0 (derived_join app0 join0 x y))
                           (derived_sim app0 sim0 x) =
    derived_sim app0 sim0 x;
  app_polin_e4 : forall x,
    derived_join app0 join0 x (derived_sim app0 sim0 x) = derived_sim app0 sim0 zero0;
  app_polin_e5 : forall x y z,
    derived_join app0 join0 x
      (derived_sim app0 sim0
        (derived_join app0 join0 (derived_sim app0 sim0 y) (derived_sim app0 sim0 z))) =
    derived_sim app0 sim0
      (derived_join app0 join0
        (derived_sim app0 sim0 (derived_join app0 join0 x y))
        (derived_sim app0 sim0 (derived_join app0 join0 x z)));
  app_polin_i1 : forall x,
    derived_sim app0 sim0 (derived_neg app0 neg0 x) = derived_sim app0 sim0 x;
  app_polin_i2 : forall x,
    derived_join app0 join0 x (derived_neg app0 neg0 x) =
    derived_sim app0 sim0 (derived_sim app0 sim0 x);
  app_polin_i3 : forall x y,
    derived_join app0 join0 (derived_neg app0 neg0 x)
                           (derived_neg app0 neg0 (derived_join app0 join0 x y)) =
    derived_join app0 join0 (derived_neg app0 neg0 x)
                           (derived_neg app0 neg0 (derived_sim app0 sim0 (derived_sim app0 sim0 y)));
  app_polin_i4 : forall x,
    derived_neg app0 neg0 (derived_neg app0 neg0 x) = x;
  app_polin_i5 : forall x y z,
    derived_join app0 join0 x
      (derived_neg app0 neg0
        (derived_join app0 join0 (derived_neg app0 neg0 y) (derived_neg app0 neg0 z))) =
    derived_neg app0 neg0
      (derived_join app0 join0
        (derived_neg app0 neg0 (derived_join app0 join0 x y))
        (derived_neg app0 neg0 (derived_join app0 join0 x z)));
  app_polin_i6 : forall x y,
    derived_join app0 join0
      (derived_neg app0 neg0 (derived_sim app0 sim0 (derived_sim app0 sim0 x)))
      (derived_neg app0 neg0 (derived_sim app0 sim0 (derived_sim app0 sim0 y))) =
    derived_neg app0 neg0 (derived_sim app0 sim0 (derived_sim app0 sim0 (derived_join app0 join0 x y)));
  app_polin_i7 : forall x y,
    derived_join app0 join0
      (derived_sim app0 sim0 (derived_sim app0 sim0 x))
      (derived_neg app0 neg0 (derived_sim app0 sim0 (derived_sim app0 sim0 y))) =
    derived_sim app0 sim0 (derived_sim app0 sim0 (derived_join app0 join0 x y))
}.

Definition code (k : nat) : stream := fun n => Nat.eqb n k.

Lemma app_join : forall x, app join x = row x.
Proof.
  intro x.
  reflexivity.
Qed.

Lemma app_sim : forall x, sim_map x = top.
Proof.
  intro x.
  reflexivity.
Qed.

Lemma app_neg : forall x, neg_map x = neg_op x.
Proof.
  intro x.
  reflexivity.
Qed.

Lemma app_row : forall x y, app (row x) y = join_op x y.
Proof.
  intros x y.
  apply stream_ext.
  intro n.
  reflexivity.
Qed.

Lemma J_spec : forall x y, J x y = join_op x y.
Proof.
  intros x y.
  unfold J.
  rewrite app_join.
  apply app_row.
Qed.

Lemma join_assoc : forall x y z, join_op (join_op x y) z = join_op x (join_op y z).
Proof.
  intros x y z.
  apply stream_ext.
  intro n.
  unfold join_op.
  destruct (x n), (y n), (z n); reflexivity.
Qed.

Lemma join_comm : forall x y, join_op x y = join_op y x.
Proof.
  intros x y.
  apply stream_ext.
  intro n.
  unfold join_op.
  destruct (x n), (y n); reflexivity.
Qed.

Lemma join_idem : forall x, join_op x x = x.
Proof.
  intro x.
  apply stream_ext.
  intro n.
  unfold join_op.
  destruct (x n); reflexivity.
Qed.

Lemma join_zero : forall x, join_op zero x = x.
Proof.
  intro x.
  apply stream_ext.
  intro n.
  unfold join_op, zero.
  destruct (x n); reflexivity.
Qed.

Lemma join_top : forall x, join_op x top = top.
Proof.
  intro x.
  apply stream_ext.
  intro n.
  unfold join_op, top.
  destruct (x n); reflexivity.
Qed.

Lemma neg_involutive : forall x, neg_op (neg_op x) = x.
Proof.
  intro x.
  apply stream_ext.
  intro n.
  unfold neg_op.
  destruct (x n); reflexivity.
Qed.

Lemma join_complement : forall x, join_op x (neg_op x) = top.
Proof.
  intro x.
  apply stream_ext.
  intro n.
  unfold join_op, neg_op, top.
  destruct (x n); reflexivity.
Qed.

Lemma neg_top_zero : neg_op top = zero.
Proof.
  apply stream_ext.
  intro n.
  unfold neg_op, top, zero.
  reflexivity.
Qed.

Lemma join_neg_absorb : forall x y,
  join_op (neg_op x) (neg_op (join_op x y)) = join_op (neg_op x) (neg_op top).
Proof.
  intros x y.
  apply stream_ext.
  intro n.
  unfold join_op, neg_op, top.
  destruct (x n), (y n); reflexivity.
Qed.

Lemma neg_join_distrib : forall x y z,
  join_op x (neg_op (join_op (neg_op y) (neg_op z))) =
  neg_op (join_op (neg_op (join_op x y)) (neg_op (join_op x z))).
Proof.
  intros x y z.
  apply stream_ext.
  intro n.
  unfold join_op, neg_op.
  destruct (x n), (y n), (z n); reflexivity.
Qed.

Theorem model_polin_s1 : forall x y z, J (J x y) z = J x (J y z).
Proof.
  intros x y z.
  repeat rewrite J_spec.
  apply join_assoc.
Qed.

Theorem model_polin_s2 : forall x y, J x y = J y x.
Proof.
  intros x y.
  repeat rewrite J_spec.
  apply join_comm.
Qed.

Theorem model_polin_s3 : forall x, J x x = x.
Proof.
  intro x.
  rewrite J_spec.
  apply join_idem.
Qed.

Theorem model_polin_s4 : forall x, J zero x = x.
Proof.
  intro x.
  rewrite J_spec.
  apply join_zero.
Qed.

Theorem model_polin_s5 : forall x, J x (sim_map zero) = sim_map zero.
Proof.
  intro x.
  rewrite J_spec.
  rewrite (app_sim zero).
  apply join_top.
Qed.

Theorem model_polin_e1 : forall x, sim_map (sim_map (sim_map x)) = sim_map x.
Proof.
  intro x.
  repeat rewrite app_sim.
  reflexivity.
Qed.

Theorem model_polin_e2 : forall x y, J (sim_map (sim_map x)) (sim_map (sim_map y)) =
                                     sim_map (sim_map (J x y)).
Proof.
  intros x y.
  repeat rewrite app_sim.
  reflexivity.
Qed.

Theorem model_polin_e3 : forall x y, J (sim_map (J x y)) (sim_map x) = sim_map x.
Proof.
  intros x y.
  rewrite J_spec.
  repeat rewrite app_sim.
  reflexivity.
Qed.

Theorem model_polin_e4 : forall x, J x (sim_map x) = sim_map zero.
Proof.
  intro x.
  rewrite J_spec.
  rewrite (app_sim x).
  rewrite (app_sim zero).
  apply join_top.
Qed.

Theorem model_polin_e5 : forall x y z,
  J x (sim_map (J (sim_map y) (sim_map z))) =
  sim_map (J (sim_map (J x y)) (sim_map (J x z))).
Proof.
  intros x y z.
  rewrite J_spec.
  repeat rewrite app_sim.
  apply join_top.
Qed.

Theorem model_polin_i1 : forall x, sim_map (neg_map x) = sim_map x.
Proof.
  intro x.
  rewrite (app_sim (neg_map x)).
  rewrite (app_sim x).
  reflexivity.
Qed.

Theorem model_polin_i2 : forall x, J x (neg_map x) = sim_map (sim_map x).
Proof.
  intro x.
  rewrite J_spec.
  rewrite app_neg.
  repeat rewrite app_sim.
  apply join_complement.
Qed.

Theorem model_polin_i3 : forall x y,
  J (neg_map x) (neg_map (J x y)) = J (neg_map x) (neg_map (sim_map (sim_map y))).
Proof.
  intros x y.
  rewrite !J_spec.
  rewrite !app_neg.
  repeat rewrite app_sim.
  apply join_neg_absorb.
Qed.

Theorem model_polin_i4 : forall x, neg_map (neg_map x) = x.
Proof.
  intro x.
  rewrite !app_neg.
  apply neg_involutive.
Qed.

Theorem model_polin_i5 : forall x y z,
  J x (neg_map (J (neg_map y) (neg_map z))) =
  neg_map (J (neg_map (J x y)) (neg_map (J x z))).
Proof.
  intros x y z.
  rewrite !J_spec.
  rewrite !app_neg.
  apply neg_join_distrib.
Qed.

Theorem model_polin_i6 : forall x y,
  J (neg_map (sim_map (sim_map x))) (neg_map (sim_map (sim_map y))) =
  neg_map (sim_map (sim_map (J x y))).
Proof.
  intros x y.
  rewrite !J_spec.
  rewrite !app_neg.
  repeat rewrite app_sim.
  rewrite neg_top_zero.
  rewrite join_idem.
  reflexivity.
Qed.

Theorem model_polin_i7 : forall x y,
  J (sim_map (sim_map x)) (neg_map (sim_map (sim_map y))) = sim_map (sim_map (J x y)).
Proof.
  intros x y.
  rewrite !J_spec.
  repeat rewrite app_sim.
  reflexivity.
Qed.

Theorem stream_model_axioms : applicative_polin_axioms stream app join neg sim zero.
Proof.
  constructor.
  - exact model_polin_s1.
  - exact model_polin_s2.
  - exact model_polin_s3.
  - exact model_polin_s4.
  - exact model_polin_s5.
  - exact model_polin_e1.
  - exact model_polin_e2.
  - exact model_polin_e3.
  - exact model_polin_e4.
  - exact model_polin_e5.
  - exact model_polin_i1.
  - exact model_polin_i2.
  - exact model_polin_i3.
  - exact model_polin_i4.
  - exact model_polin_i5.
  - exact model_polin_i6.
  - exact model_polin_i7.
Qed.

Lemma code_injective : forall m n, code m = code n -> m = n.
Proof.
  intros m n H.
  apply (f_equal (fun f => f m)) in H.
  unfold code in H.
  rewrite Nat.eqb_refl in H.
  symmetry in H.
  apply Nat.eqb_eq in H.
  exact H.
Qed.

Theorem stream_infinite : infinite stream.
Proof.
  exists code.
  exact code_injective.
Qed.

Theorem stream_nontrivial : exists x y : stream, x <> y.
Proof.
  exists zero, join.
  intro H.
  apply (f_equal (fun f => f 0)) in H.
  simpl in H.
  discriminate.
Qed.

Lemma join_not_in_left_join_image : forall x, app join x <> join.
Proof.
  intros x H.
  apply (f_equal (fun f => f 0)) in H.
  simpl in H.
  discriminate.
Qed.

Lemma sim_not_in_left_join_image : forall x, app join x <> sim.
Proof.
  intros x H.
  apply (f_equal (fun f => f 0)) in H.
  simpl in H.
  discriminate.
Qed.

Lemma neg_not_in_left_join_image : forall x, app join x <> neg.
Proof.
  intros x H.
  apply (f_equal (fun f => f 0)) in H.
  simpl in H.
  discriminate.
Qed.

Lemma sim_map_is_left_join_row : forall x, sim_map x = J top x.
Proof.
  intro x.
  rewrite J_spec.
  rewrite app_sim.
  rewrite join_comm.
  symmetry.
  apply join_top.
Qed.

Theorem neg_map_not_left_join_row_representable :
  ~ exists c, forall x, neg_map x = J c x.
Proof.
  intros [c Hc].
  pose proof (Hc zero) as Hz.
  rewrite J_spec in Hz.
  rewrite app_neg in Hz.
  rewrite join_comm in Hz.
  rewrite join_zero in Hz.
  assert (c = top) as Hctop.
  {
    transitivity (neg_op zero).
    - symmetry. exact Hz.
    - apply stream_ext. intro n. unfold neg_op, zero, top. reflexivity.
  }
  pose proof (Hc top) as Htop.
  rewrite Hctop in Htop.
  rewrite J_spec in Htop.
  rewrite app_neg in Htop.
  rewrite join_top in Htop.
  rewrite neg_top_zero in Htop.
  apply (f_equal (fun f => f 0)) in Htop.
  discriminate.
Qed.

Theorem left_join_not_surjective : exists y, forall x, app join x <> y.
Proof.
  exists join.
  exact join_not_in_left_join_image.
Qed.

Theorem infinite_nontrivial_stream_model :
  applicative_polin_axioms stream app join neg sim zero /\
  infinite stream /\
  (exists x y : stream, x <> y).
Proof.
  split.
  - exact stream_model_axioms.
  - split.
    + exact stream_infinite.
    + exact stream_nontrivial.
Qed.


(* S-combinator is not compatible with the stream model *)

Definition s_comb_law (s : stream) : Prop :=
  forall x y z, app (app (app s x) y) z = app (app x z) (app y z).

Lemma app_zero : forall x, app zero x = x.
Proof.
  intro x.
  apply stream_ext.
  intro n.
  reflexivity.
Qed.

Lemma app_top_top : app top top = zero.
Proof.
  apply stream_ext.
  intro n.
  reflexivity.
Qed.

Lemma app_false0_top : forall t, t 0 = false -> app t top = top.
Proof.
  intros t H0.
  apply stream_ext.
  intro n.
  unfold app.
  rewrite H0.
  unfold join_op, tail, top.
  destruct (t (S n)); reflexivity.
Qed.

Lemma app_prefix10 : forall t x, t 0 = true -> t 1 = false -> app t x = row x.
Proof.
  intros t x H0 H1.
  apply stream_ext.
  intro n.
  unfold app.
  rewrite H0.
  rewrite H1.
  reflexivity.
Qed.

Lemma row_top_neq_zero : row top <> zero.
Proof.
  intro H.
  apply (f_equal (fun f => f 1)) in H.
  simpl in H.
  discriminate.
Qed.

Lemma app_prefix11_zero : forall t, t 0 = true -> t 1 = true -> app t zero = top.
Proof.
  intros t H0 H1.
  apply stream_ext.
  intro n.
  unfold app.
  rewrite H0.
  rewrite H1.
  destruct (t 2); reflexivity.
Qed.

Lemma no_self_application_element : forall t, ~ (forall z, app t z = app z z).
Proof.
  intros t Hself.
  destruct (t 0) eqn:H0.
  - destruct (t 1) eqn:H1.
    + pose proof (Hself zero) as Hz.
      rewrite (app_prefix11_zero t H0 H1) in Hz.
      rewrite app_zero in Hz.
      unfold zero, top in Hz.
      apply (f_equal (fun f => f 0)) in Hz.
      discriminate.
    + pose proof (Hself top) as Ht.
      rewrite (app_prefix10 t top H0 H1) in Ht.
      rewrite app_top_top in Ht.
      exact (row_top_neq_zero Ht).
  - pose proof (Hself top) as Ht.
    rewrite (app_false0_top t H0) in Ht.
    rewrite app_top_top in Ht.
    unfold zero, top in Ht.
    apply (f_equal (fun f => f 0)) in Ht.
    discriminate.
Qed.

Theorem no_s_comb_in_stream_model : forall s, ~ s_comb_law s.
Proof.
  intros s Hs.
  set (t := app (app s zero) zero).
  apply (no_self_application_element t).
  intro z.
  unfold t.
  rewrite Hs.
  rewrite !app_zero.
  reflexivity.
Qed.

Corollary no_stream_s_comb : ~ exists s, s_comb_law s.
Proof.
  intros [s Hs].
  exact (no_s_comb_in_stream_model s Hs).
Qed.
