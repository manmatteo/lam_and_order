(* Signed Boolean carrier for the active search path.

  An element carries separate positive and negative predicates on X, subject
  to coherence and totality. This is a Boolean algebra whose negation swaps
  the two polarities.

  The key point is structural: on inhabited carriers this Boolean negation is
  not monotone for the induced Boolean order. So the abstract monotone-route
  collapse theorem does not rule this carrier out by itself. *)

From Stdlib Require Import Logic.Classical_Prop Logic.FunctionalExtensionality Logic.PropExtensionality Logic.ProofIrrelevance.

Require Import ApplicativeGraphDomainModel.

Section SignedPowerset.

Context {X : Type}.

Record signed := {
  spos : X -> Prop;
  snegp : X -> Prop;
  signed_coherent : forall x, ~ (spos x /\ snegp x);
  signed_total : forall x, spos x \/ snegp x
}.

Lemma signed_neg_determined : forall A x, snegp A x <-> ~ spos A x.
Proof.
  intros A x.
  split.
  - intro Hneg.
    intro Hpos.
    exact ((signed_coherent A x) (conj Hpos Hneg)).
  - intro Hnpos.
    destruct (signed_total A x) as [Hpos | Hneg].
    + contradiction.
    + exact Hneg.
Qed.

Lemma signed_ext : forall A B : signed, (forall x, spos A x <-> spos B x) -> A = B.
Proof.
  intros A B Hpos.
  destruct A as [Apos Aneg Acoh Atot].
  destruct B as [Bpos Bneg Bcoh Btot].
  simpl in Hpos.
  assert (HApos : Apos = Bpos).
  {
    apply functional_extensionality.
    intro x.
    apply propositional_extensionality.
    apply Hpos.
  }
  assert (HAneg : Aneg = Bneg).
  {
    apply functional_extensionality.
    intro x.
    apply propositional_extensionality.
    split.
    - intro HAnegx.
      destruct (Btot x) as [HBposx | HBnegx].
      + exfalso.
        apply (Acoh x).
        split.
        * apply (proj2 (Hpos x)).
          exact HBposx.
        * exact HAnegx.
      + exact HBnegx.
    - intro HBnegx.
      destruct (Atot x) as [HAposx | HAnegx].
      + exfalso.
        apply (Bcoh x).
        split.
        * apply (proj1 (Hpos x)).
          exact HAposx.
        * exact HBnegx.
      + exact HAnegx.
  }
  destruct HApos, HAneg.
  assert (Acoh = Bcoh) by apply proof_irrelevance.
  assert (Atot = Btot) by apply proof_irrelevance.
  subst.
  reflexivity.
Qed.

Definition signed_zero : signed.
Proof.
  refine {| spos := fun _ => False; snegp := fun _ => True |}.
  - intros x [Hfalse _]. exact Hfalse.
  - intro x. right. exact I.
Defined.

Definition signed_top : signed.
Proof.
  refine {| spos := fun _ => True; snegp := fun _ => False |}.
  - intros x [_ Hfalse]. exact Hfalse.
  - intro x. left. exact I.
Defined.

Definition signed_join (A B : signed) : signed.
Proof.
  refine
    {| spos := fun x => spos A x \/ spos B x;
       snegp := fun x => snegp A x /\ snegp B x |}.
  - intros x [[HA | HB] [HNA HNB]].
    + exact ((signed_coherent A x) (conj HA HNA)).
    + exact ((signed_coherent B x) (conj HB HNB)).
  - intro x.
    destruct (signed_total A x) as [HA | HNA].
    + left. now left.
    + destruct (signed_total B x) as [HB | HNB].
      * left. now right.
      * right. split; assumption.
Defined.

Definition signed_neg (A : signed) : signed.
Proof.
  refine {| spos := snegp A; snegp := spos A |}.
  - intros x [Hneg Hpos].
    exact ((signed_coherent A x) (conj Hpos Hneg)).
  - intro x.
    destruct (signed_total A x) as [Hpos | Hneg].
    + right. exact Hpos.
    + left. exact Hneg.
Defined.

Theorem signed_boolean_domain_laws :
  @boolean_domain_laws signed signed_join signed_neg signed_zero signed_top.
Proof.
  constructor; intros.
  - apply signed_ext. intro t. simpl. tauto.
  - apply signed_ext. intro t. simpl. tauto.
  - apply signed_ext. intro t. simpl. tauto.
  - apply signed_ext. intro t. simpl. tauto.
  - apply signed_ext. intro t. simpl. tauto.
  - apply signed_ext. intro t. simpl.
    rewrite !signed_neg_determined.
    tauto.
  - apply signed_ext. intro t. simpl. tauto.
  - apply signed_ext. intro t. simpl. tauto.
  - apply signed_ext. intro t. simpl. tauto.
  - apply signed_ext. intro t. simpl. tauto.
Qed.

Lemma signed_top_neq_zero :
  inhabited X ->
  signed_top <> signed_zero.
Proof.
  intros [x0] Heq.
  pose proof (f_equal spos Heq) as Hs.
  pose proof (f_equal (fun f : X -> Prop => f x0) Hs) as Hx.
  change (True = False) in Hx.
  assert (False).
  {
    rewrite <- Hx.
    exact I.
  }
  contradiction.
Qed.

Theorem signed_neg_not_monotone :
  inhabited X ->
  ~ @unary_monotone signed signed_join signed_neg.
Proof.
  intros Hinh Hmono.
  pose proof (@monotone_neg_forces_collapse
                signed signed_join signed_neg signed_zero signed_top
                signed_boolean_domain_laws Hmono) as Hcollapse.
  exact (signed_top_neq_zero Hinh Hcollapse).
Qed.

Theorem no_signed_unary_reifier :
  inhabited X ->
  forall (app0 : signed -> signed -> signed) (reify : (signed -> signed) -> signed),
    ~ (forall f x, app0 (reify f) x = f x).
Proof.
  intros [x0] app0 reify Hreify.
  pose proof (Hreify (fun A : signed => signed_neg (app0 A A))
                     (reify (fun A : signed => signed_neg (app0 A A)))) as Hd.
  pose proof (f_equal spos Hd) as Hs.
  pose proof (f_equal (fun p : X -> Prop => p x0) Hs) as Hx.
  simpl in Hx.
  set (E := app0 (reify (fun A : signed => signed_neg (app0 A A)))
                  (reify (fun A : signed => signed_neg (app0 A A)))) in *.
  assert (spos E x0 <-> ~ spos E x0) as HP.
  {
    split; intro Hp.
    - rewrite Hx in Hp.
      exact ((proj1 (signed_neg_determined E x0)) Hp).
    - apply (proj2 (signed_neg_determined E x0)) in Hp.
      rewrite <- Hx in Hp.
      exact Hp.
  }
  destruct HP as [HP1 HP2].
  assert (~ spos E x0) as HnP.
  { intro Hp. exact (HP1 Hp Hp). }
  exact (HnP (HP2 HnP)).
Qed.

End SignedPowerset.

(* Plain powersets are an earlier special case of the same reifier obstruction. *)

Definition pset := nat -> Prop.

Theorem no_pset_unary_reifier :
  forall (app0 : pset -> pset -> pset) (reify : (pset -> pset) -> pset),
    ~ (forall f x, app0 (reify f) x = f x).
Proof.
  intros app0 reify Hreify.
  set (diag := fun X : pset => fun n => ~ app0 X X n).
  set (d := reify diag).
  pose proof (Hreify diag d) as Hd.
  pose proof (f_equal (fun s : pset => s 0) Hd) as H0.
  unfold diag in H0.
  simpl in H0.
  change (app0 d d 0 = ~ app0 d d 0) in H0.
  set (P := app0 d d 0) in *.
  assert (P <-> ~ P) as HP.
  {
    split; intro Hp.
    - rewrite H0 in Hp. exact Hp.
    - rewrite <- H0 in Hp. exact Hp.
  }
  destruct HP as [HP1 HP2].
  assert (~ P) as HnP.
  { intro Hp. exact (HP1 Hp Hp). }
  exact (HnP (HP2 HnP)).
Qed.

Corollary no_pset_reflexive_domain_recipe :
  forall (app0 : pset -> pset -> pset) (reify : (pset -> pset) -> pset),
    ~ (forall f x, app0 (reify f) x = f x).
Proof.
  exact no_pset_unary_reifier.
Qed.