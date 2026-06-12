(* Negative answer to the frontier question of ApplicativePolinSKFrontier.v:

     There is NO nontrivial model of applicative_polin_sk_axioms.

   The reason is a fixpoint obstruction.  In any applicative structure
   satisfying the S and K laws, every element f has a fixpoint
   (X = W W with W = S (K f) (S I I), so that X = f X).  In particular
   the derived unary operations ∼ (sim) and ¬ (neg) both have fixpoints.
   But the Polin identities force:

     1. any fixpoint of ∼ equals ∼0          (e4 + s3),
        hence ∼∼0 = ∼0;
     2. then ∼∼x = ∼0 for every x            (e2 + s2 + s4 + s5);
     3. then ¬0 = ∼0                          (i3 at x:=0 + i4 + s2/s4/s5);
        hence ¬∼0 = 0                         (i4);
     4. any fixpoint of ¬ equals ∼0           (i2 + step 2 + s3),
        hence ¬∼0 = ∼0, so ∼0 = 0;
     5. then every x = x ∨ 0 = x ∨ ∼0 = ∼0    (s2 + s4 + s5):
        the algebra is trivial.

   Only axioms s2, s3, s4, s5, e2, e4, i2, i3, i4 are needed. *)

Require Import ApplicativeInfiniteModel ApplicativePolinCombinators.

Section PolinFixpointCollapse.

  Context {U : Type}.
  Variable app0 : U -> U -> U.
  Variables join0 neg0 sim0 zero0 : U.

  Hypothesis HP : applicative_polin_axioms U app0 join0 neg0 sim0 zero0.

  Local Notation Jn x y := (derived_join app0 join0 x y).
  Local Notation Sm x := (derived_sim app0 sim0 x).
  Local Notation Ng x := (derived_neg app0 neg0 x).
  Local Notation Top := (derived_sim app0 sim0 zero0).

  Hypothesis sim_has_fixpoint : exists e, Sm e = e.
  Hypothesis neg_has_fixpoint : exists e, Ng e = e.

  (* Step 1: the fixpoint of ∼ is ∼0, hence ∼∼0 = ∼0. *)
  Lemma sim_fixpoint_is_top : forall e, Sm e = e -> e = Top.
  Proof.
    intros e He.
    rewrite <- (app_polin_e4 _ _ _ _ _ _ HP e).
    rewrite He.
    symmetry.
    apply (app_polin_s3 _ _ _ _ _ _ HP).
  Qed.

  Lemma sim_top_fixed : Sm Top = Top.
  Proof.
    destruct sim_has_fixpoint as [e He].
    pose proof (sim_fixpoint_is_top e He) as Hetop.
    rewrite <- Hetop.
    exact He.
  Qed.

  (* Step 2: ∼∼x = ∼0 for every x. *)
  Lemma join_zero_r : forall x, Jn x zero0 = x.
  Proof.
    intro x.
    rewrite (app_polin_s2 _ _ _ _ _ _ HP).
    apply (app_polin_s4 _ _ _ _ _ _ HP).
  Qed.

  Lemma sim_sim_const : forall x, Sm (Sm x) = Top.
  Proof.
    intro x.
    pose proof (app_polin_e2 _ _ _ _ _ _ HP x zero0) as He2.
    rewrite sim_top_fixed in He2.
    rewrite (app_polin_s5 _ _ _ _ _ _ HP) in He2.
    rewrite join_zero_r in He2.
    symmetry. exact He2.
  Qed.

  (* Step 3: ¬0 = ∼0, hence ¬∼0 = 0. *)
  Lemma neg_zero_join_const : forall z, Jn (Ng zero0) z = Jn (Ng zero0) (Ng Top).
  Proof.
    intro z.
    pose proof (app_polin_i3 _ _ _ _ _ _ HP zero0 (Ng z)) as Hi3.
    rewrite (app_polin_s4 _ _ _ _ _ _ HP) in Hi3.
    rewrite (app_polin_i4 _ _ _ _ _ _ HP) in Hi3.
    rewrite (sim_sim_const (Ng z)) in Hi3.
    exact Hi3.
  Qed.

  Lemma neg_zero_is_top : Ng zero0 = Top.
  Proof.
    transitivity (Jn (Ng zero0) (Ng Top)).
    - rewrite <- (neg_zero_join_const zero0).
      symmetry. apply join_zero_r.
    - rewrite <- (neg_zero_join_const Top).
      apply (app_polin_s5 _ _ _ _ _ _ HP).
  Qed.

  Lemma neg_top_is_zero : Ng Top = zero0.
  Proof.
    rewrite <- neg_zero_is_top.
    apply (app_polin_i4 _ _ _ _ _ _ HP).
  Qed.

  (* Step 4: the fixpoint of ¬ is ∼0, hence ∼0 = 0. *)
  Lemma neg_fixpoint_is_top : forall e, Ng e = e -> e = Top.
  Proof.
    intros e He.
    rewrite <- (sim_sim_const e).
    rewrite <- (app_polin_i2 _ _ _ _ _ _ HP e).
    rewrite He.
    symmetry.
    apply (app_polin_s3 _ _ _ _ _ _ HP).
  Qed.

  Lemma top_is_zero : Top = zero0.
  Proof.
    destruct neg_has_fixpoint as [e He].
    pose proof (neg_fixpoint_is_top e He) as Hetop.
    transitivity (Ng Top).
    - rewrite <- Hetop.
      symmetry. exact He.
    - exact neg_top_is_zero.
  Qed.

  (* Step 5: collapse. *)
  Theorem polin_fixpoint_collapse : forall x y : U, x = y.
  Proof.
    assert (Hall : forall x : U, x = Top).
    {
      intro x.
      transitivity (Jn x Top).
      - rewrite top_is_zero.
        symmetry. apply join_zero_r.
      - apply (app_polin_s5 _ _ _ _ _ _ HP).
    }
    intros x y.
    rewrite (Hall x), (Hall y).
    reflexivity.
  Qed.

End PolinFixpointCollapse.

(* The S and K laws provide the two fixpoints. *)

Section SKGivesFixpoints.

  Context {U : Type}.
  Variable app0 : U -> U -> U.
  Variables s0 k0 : U.

  Hypothesis Hs : s_comb_law_at app0 s0.
  Hypothesis Hk : k_comb_law_at app0 k0.

  Let i0 : U := i_from_sk app0 s0 k0.

  Let sii : U := app0 (app0 s0 i0) i0.

  Definition fix_of (f : U) : U :=
    let w := app0 (app0 s0 (app0 k0 f)) sii in
    app0 w w.

  Lemma sii_self_app : forall z, app0 sii z = app0 z z.
  Proof.
    intro z.
    unfold sii.
    rewrite Hs.
    assert (Hi : forall x, app0 i0 x = x).
    { intro x. apply (i_from_sk_spec app0 s0 k0 Hs Hk). }
    rewrite !Hi.
    reflexivity.
  Qed.

  Lemma fix_of_spec : forall f, fix_of f = app0 f (fix_of f).
  Proof.
    intro f.
    unfold fix_of.
    set (w := app0 (app0 s0 (app0 k0 f)) sii).
    assert (Hw : forall z, app0 w z = app0 f (app0 z z)).
    {
      intro z.
      unfold w.
      rewrite Hs.
      rewrite Hk.
      rewrite sii_self_app.
      reflexivity.
    }
    apply Hw.
  Qed.

End SKGivesFixpoints.

(* Main theorem: the frontier question has a negative answer. *)

Theorem no_nontrivial_polin_sk_model :
  forall (U : Type) (app0 : U -> U -> U) (join0 neg0 sim0 zero0 s0 k0 : U),
    applicative_polin_sk_axioms U app0 join0 neg0 sim0 zero0 s0 k0 ->
    forall x y : U, x = y.
Proof.
  intros U app0 join0 neg0 sim0 zero0 s0 k0 [Hbase HsLaw HkLaw].
  apply (polin_fixpoint_collapse app0 join0 neg0 sim0 zero0 Hbase).
  - exists (fix_of app0 s0 k0 sim0).
    symmetry. apply (fix_of_spec app0 s0 k0 HsLaw HkLaw).
  - exists (fix_of app0 s0 k0 neg0).
    symmetry. apply (fix_of_spec app0 s0 k0 HsLaw HkLaw).
Qed.

(* A fortiori: no lambda model, no combinatory algebra, and no nontrivial
   applicative structure with any fixpoint-combinator element can carry the
   applicative Polin structure.  The only hypothesis really used is that the
   derived ∼ and ¬ maps have fixpoints. *)
