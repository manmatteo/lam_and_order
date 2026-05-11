(* Finite collapse for the applicative Polin axioms: 
   There is no nontrivial model of a theory of application + polin axioms *)

From Stdlib Require Import Lists.List Lia.
Import ListNotations.

Section CollapseScope.
  Context {U : Type}.

  Variable app : U -> U -> U.
  Variables join neg sim zero : U.

  Definition J (x y : U) : U := app (app join x) y.
  Definition left_join (x : U) : U := app join x.
  Definition neg_map (x : U) : U := app neg x.
  Definition sim_map (x : U) : U := app sim x.

  Hypothesis polin_s1 : forall x y z, J (J x y) z = J x (J y z).
  Hypothesis polin_s2 : forall x y, J x y = J y x.
  Hypothesis polin_s3 : forall x, J x x = x.
  Hypothesis polin_s4 : forall x, J zero x = x.
  Hypothesis polin_s5 : forall x, J x (sim_map zero) = sim_map zero.
  Hypothesis polin_i2 : forall x, J x (neg_map x) = sim_map (sim_map x).
  Hypothesis polin_i4 : forall x, neg_map (neg_map x) = x.

  Lemma left_join_injective : forall x y, left_join x = left_join y -> x = y.
  Proof.
    intros x y H.
    assert (Hxy : J x y = y).
    {
      unfold J.
      change (app (left_join x) y = y).
      rewrite H.
      unfold left_join.
      apply polin_s3.
    }
    assert (Hyx : J x y = x).
    {
      rewrite polin_s2.
      unfold J.
      change (app (left_join y) x = x).
      rewrite <- H.
      unfold left_join.
      apply polin_s3.
    }
    now rewrite Hxy in Hyx.
  Qed.

  Lemma row_idempotent : forall c x, J c (J c x) = J c x.
  Proof.
    intros c x.
    rewrite <- (polin_s1 c c x).
    now rewrite polin_s3.
  Qed.

  Lemma row_map_idempotent :
    forall c (f : U -> U),
      (forall y, f y = J c y) ->
      forall y, f (f y) = f y.
  Proof.
    intros c f Hrow y.
    rewrite (Hrow (f y)).
    rewrite (Hrow y) at 2.
    rewrite (Hrow y).
    apply row_idempotent.
  Qed.

  Lemma row_involution_is_id :
    forall c (f : U -> U),
      (forall y, f y = J c y) ->
      (forall y, f (f y) = y) ->
      forall y, f y = y.
  Proof.
    intros c f Hrow Hinv y.
    rewrite <- (row_map_idempotent c f Hrow y).
    apply Hinv.
  Qed.

  Theorem collapse_from_neg_sim_rows :
    (exists n, forall y, neg_map y = J n y) ->
    (exists s, forall y, sim_map y = J s y) ->
    forall x, x = zero.
  Proof.
    intros [n Hneg_row] [s Hsim_row] x.

    assert (Hneg_id : forall y, neg_map y = y).
    { eapply row_involution_is_id; [exact Hneg_row | exact polin_i4]. }

    assert (Hsim_square : forall y, sim_map (sim_map y) = y).
    {
      intro y.
      specialize (polin_i2 y) as Hi2.
      rewrite Hneg_id in Hi2.
      rewrite polin_s3 in Hi2.
      exact (eq_sym Hi2).
    }

    assert (Hsim_id : forall y, sim_map y = y).
    { eapply row_involution_is_id; [exact Hsim_row | exact Hsim_square]. }

    specialize (polin_s5 x) as Hx.
    rewrite Hsim_id in Hx.
    rewrite polin_s2 in Hx.
    rewrite polin_s4 in Hx.
    exact Hx.
  Qed.

  Theorem collapse_from_neg_sim_in_left_join_image :
    (exists n, left_join n = neg) ->
    (exists s, left_join s = sim) ->
    forall x, x = zero.
  Proof.
    intros [n Hn] [s Hs].
    apply collapse_from_neg_sim_rows.
    - exists n. intro y. unfold neg_map, J, left_join. now rewrite <- Hn.
    - exists s. intro y. unfold sim_map, J, left_join. now rewrite <- Hs.
  Qed.

  Theorem collapse_from_left_join_surjective :
    (forall y, exists x, left_join x = y) ->
    forall x, x = zero.
  Proof.
    intro Hsurj.
    apply collapse_from_neg_sim_in_left_join_image.
    - exact (Hsurj neg).
    - exact (Hsurj sim).
  Qed.

  Variable enum : list U.
  Hypothesis enum_nodup : NoDup enum.
  Hypothesis enum_complete : forall x, In x enum.
  Variable eq_dec : forall x y : U, {x = y} + {x <> y}.

  Lemma nodup_map_left_join_aux :
    forall l,
      NoDup l ->
      NoDup (map left_join l).
  Proof.
    intros l Hnodup.
    induction Hnodup as [|x xs Hnotin Hnodup IH]; simpl.
    - constructor.
    - constructor.
      + intro Hin.
        apply in_map_iff in Hin.
        destruct Hin as [y [Hy Hin]].
        apply Hnotin.
        apply left_join_injective in Hy.
        now subst.
      + exact IH.
  Qed.

  Lemma nodup_map_left_join : NoDup (map left_join enum).
  Proof.
    apply nodup_map_left_join_aux.
    exact enum_nodup.
  Qed.

  Lemma finite_left_join_surjective : forall y, exists x, left_join x = y.
  Proof.
    intro y.
    destruct (in_dec eq_dec y (map left_join enum)) as [Hin | Hnot].
    - apply in_map_iff in Hin.
      destruct Hin as [x [Hx2 _]].
      now exists x.
    - assert (Hy : In y enum).
      { apply enum_complete. }
      assert (Hnodup_map : NoDup (map left_join enum)).
      { apply nodup_map_left_join. }
      destruct (in_split y enum Hy) as [l1 [l2 Henum]].
      assert (Hincl : incl (map left_join enum) (l1 ++ l2)).
      {
        intros z Hz.
        assert (Hz_enum : In z enum).
        { apply enum_complete. }
        rewrite Henum in Hz_enum.
        apply in_app_iff in Hz_enum.
        apply in_app_iff.
        destruct Hz_enum as [Hz1 | Hz2].
        - now left.
        - simpl in Hz2.
          destruct Hz2 as [Hz2 | Hz2].
          + subst z. exfalso. apply Hnot. exact Hz.
          + now right.
      }
      assert (Hlen : length (map left_join enum) <= length (l1 ++ l2)).
      { apply NoDup_incl_length; assumption. }
        rewrite length_map, Henum, !length_app in Hlen.
        simpl in Hlen.
        lia.
  Qed.

  Theorem finite_model_collapse : forall x : U, x = zero.
  Proof.
    apply collapse_from_left_join_surjective.
    apply finite_left_join_surjective.
  Qed.

  Corollary nontrivial_model_requires_neg_or_sim_out_of_left_join_image :
    (exists a b : U, a <> b) ->
    ~ ((exists n, left_join n = neg) /\ (exists s, left_join s = sim)).
  Proof.
    intros [a [b Hneq]] [[n Hn] [s Hs]].
    pose proof (collapse_from_neg_sim_in_left_join_image
                  (ex_intro _ n Hn) (ex_intro _ s Hs) a) as Ha.
    pose proof (collapse_from_neg_sim_in_left_join_image
                  (ex_intro _ n Hn) (ex_intro _ s Hs) b) as Hb.
    apply Hneq.
    transitivity zero.
    - exact Ha.
    - symmetry. exact Hb.
  Qed.

  Corollary nontrivial_model_requires_neg_or_sim_not_row_representable :
    (exists a b : U, a <> b) ->
    ~ ((exists n, forall y, neg_map y = J n y) /\
       (exists s, forall y, sim_map y = J s y)).
  Proof.
    intros [a [b Hneq]] [[n Hn] [s Hs]].
    pose proof (collapse_from_neg_sim_rows
                  (ex_intro _ n Hn) (ex_intro _ s Hs) a) as Ha.
    pose proof (collapse_from_neg_sim_rows
                  (ex_intro _ n Hn) (ex_intro _ s Hs) b) as Hb.
    apply Hneq.
    transitivity zero.
    - exact Ha.
    - symmetry. exact Hb.
  Qed.

  Corollary nontrivial_model_with_sim_row_requires_neg_not_row_representable :
    (exists a b : U, a <> b) ->
    (exists s, forall y, sim_map y = J s y) ->
    ~ (exists n, forall y, neg_map y = J n y).
  Proof.
    intros Hnontriv Hsim [n Hn].
    apply (nontrivial_model_requires_neg_or_sim_not_row_representable Hnontriv).
    split.
    - exists n. exact Hn.
    - exact Hsim.
  Qed.

  Corollary finite_model_singleton : forall x y : U, x = y.
  Proof.
    intros x y.
    transitivity zero.
    - apply finite_model_collapse.
    - symmetry. apply finite_model_collapse.
  Qed.

  Corollary no_nontrivial_finite_model : forall a b : U, a <> b -> False.
  Proof.
    intros a b Hneq.
    apply Hneq.
    apply finite_model_singleton.
  Qed.
End CollapseScope.
