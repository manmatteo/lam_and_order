Require Import ApplicativeInfiniteModel.

Definition s_comb_law_at {U : Type} (app0 : U -> U -> U) (s : U) : Prop :=
  forall x y z, app0 (app0 (app0 s x) y) z = app0 (app0 x z) (app0 y z).

Definition k_comb_law_at {U : Type} (app0 : U -> U -> U) (k : U) : Prop :=
  forall x y, app0 (app0 k x) y = x.

Definition i_comb_law_at {U : Type} (app0 : U -> U -> U) (i : U) : Prop :=
  forall x, app0 i x = x.

Definition self_application_element {U : Type} (app0 : U -> U -> U) (t : U) : Prop :=
  forall z, app0 t z = app0 z z.

Record applicative_polin_s_axioms
    (U : Type) (app0 : U -> U -> U) (join0 neg0 sim0 zero0 s0 : U) : Prop := {
  polin_s_base : applicative_polin_axioms U app0 join0 neg0 sim0 zero0;
  polin_s_comb : s_comb_law_at app0 s0;
}.

Record applicative_polin_sk_axioms
    (U : Type) (app0 : U -> U -> U) (join0 neg0 sim0 zero0 s0 k0 : U) : Prop := {
  polin_sk_base : applicative_polin_axioms U app0 join0 neg0 sim0 zero0;
  polin_sk_s : s_comb_law_at app0 s0;
  polin_sk_k : k_comb_law_at app0 k0;
}.

Section GenericCombinators.

Context {U : Type}.
Context (app0 : U -> U -> U).

Definition diagonalizer (s x : U) : U := app0 (app0 s x) x.

Definition i_from_sk (s k : U) : U := app0 (app0 s k) k.

Lemma s_diagonalizer_law :
  forall s x z,
    s_comb_law_at app0 s ->
    app0 (diagonalizer s x) z = app0 (app0 x z) (app0 x z).
Proof.
  intros s x z Hs.
  unfold diagonalizer.
  apply Hs.
Qed.

Lemma s_identity_self_application :
  forall s i,
    s_comb_law_at app0 s ->
    i_comb_law_at app0 i ->
    self_application_element app0 (diagonalizer s i).
Proof.
  intros s i Hs Hi z.
  rewrite s_diagonalizer_law with (s := s) (x := i) (z := z); try exact Hs.
  rewrite !Hi.
  reflexivity.
Qed.

Lemma s_zero_zero_self_application :
  forall s zero0,
    s_comb_law_at app0 s ->
    (forall x, app0 zero0 x = x) ->
    self_application_element app0 (app0 (app0 s zero0) zero0).
Proof.
  intros s zero0 Hs Hz.
  exact (s_identity_self_application s zero0 Hs Hz).
Qed.

Lemma i_from_sk_spec :
  forall s k,
    s_comb_law_at app0 s ->
    k_comb_law_at app0 k ->
    i_comb_law_at app0 (i_from_sk s k).
Proof.
  intros s k Hs Hk x.
  unfold i_from_sk.
  rewrite Hs.
  rewrite Hk.
  reflexivity.
Qed.

Lemma sk_self_application :
  forall s k,
    s_comb_law_at app0 s ->
    k_comb_law_at app0 k ->
    self_application_element app0 (diagonalizer s (i_from_sk s k)).
Proof.
  intros s k Hs Hk.
  apply s_identity_self_application.
  exact Hs.
  apply i_from_sk_spec; assumption.
Qed.

End GenericCombinators.

Lemma stream_s_comb_law_equiv : forall s, s_comb_law s <-> s_comb_law_at app s.
Proof.
  intro s.
  split; intro Hs; exact Hs.
Qed.

Lemma stream_s_comb_produces_self_application :
  forall s,
    s_comb_law_at app s ->
    self_application_element app (app (app s zero) zero).
Proof.
  intros s Hs.
  apply s_zero_zero_self_application.
  exact Hs.
  exact app_zero.
Qed.

Theorem stream_no_s_comb_via_generic_interface : forall s, ~ s_comb_law_at app s.
Proof.
  intros s Hs.
  apply (no_self_application_element (app (app s zero) zero)).
  exact (stream_s_comb_produces_self_application s Hs).
Qed.

Theorem stream_no_sk_combinators :
  forall s k, ~ (s_comb_law_at app s /\ k_comb_law_at app k).
Proof.
  intros s k [Hs _].
  exact (stream_no_s_comb_via_generic_interface s Hs).
Qed.