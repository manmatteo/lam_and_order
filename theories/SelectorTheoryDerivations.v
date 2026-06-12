(* New derivations in the selector theory T3 = lambda-beta + (A) + (B) + (C),
   obtained from the copy-congruence phenomenon (June 2026):

     (A)  m2 x y y = x        (B)  m3 x x y = y        (C)  m2 x x y = m3 x y y

   Because a lambda-theory is a congruence, the schemes fire on convertible
   copies, and double fixpoints manufacture convertible copies in argument
   positions 2,3.  This yields:

     t2_diag    :  mu z. m2 x z z       = x      (pointwise (A))
     d2_eq      :  mu y. mu z. m2 x y z = x      (copy-congruence + (A))
     m2xx_fix   :  mu z. m2 x x z       = x
     star_m3    :  mu z. m3 x z z       = x      (the old DB3-left target!)

   and the decisive localization:

     collapse_iff_d3 :  (forall x, mu y. mu z. m3 x y z = x)  <->  triviality.

   So the fate of T3 -- hence of the selector route to order-incompleteness --
   rests on the single equation d3 x = x.  The protecting asymmetry: double-mu
   creates copies in positions 2,3, which (A) consumes but (B) (positions 1,2)
   does not.

   The section is hypothesis-only (no global axioms).  The mu hypotheses are
   satisfied in the term model of any lambda-theory by mu f := Y(\x. f x) for
   bodies built from the signature, with mu_ext the xi-rule; as elsewhere in
   this development, instantiation requires restricting to definable bodies. *)

Require Import Setoid.

Section SelectorTheory.

  Context {U : Type}.
  Variable app0 : U -> U -> U.
  Variables m2 m3 : U.

  Definition t2 (x y z : U) : U := app0 (app0 (app0 m2 x) y) z.
  Definition t3 (x y z : U) : U := app0 (app0 (app0 m3 x) y) z.

  Variable mu : (U -> U) -> U.
  Hypothesis mu_def : forall f, mu f = f (mu f).
  Hypothesis mu_ext : forall f g, (forall x, f x = g x) -> mu f = mu g.

  Hypothesis selA   : forall x y, t2 x y y = x.
  Hypothesis bridgeC : forall x y, t2 x x y = t3 x y y.
  Hypothesis selB   : forall x y, t3 x x y = y.

  (* mu of a constant function is that constant. *)
  Lemma mu_const : forall c : U, mu (fun _ => c) = c.
  Proof.
    intro c.
    rewrite (mu_def (fun _ => c)) at 1.
    reflexivity.
  Qed.

  (* (i) The single diagonal: pointwise (A). *)
  Lemma t2_diag : forall x, mu (fun z => t2 x z z) = x.
  Proof.
    intro x.
    rewrite (mu_ext (fun z => t2 x z z) (fun _ => x)).
    - apply mu_const.
    - intro z. apply selA.
  Qed.

  (* (ii) The double fixpoint over m2 dies by copy-congruence + (A). *)
  Lemma d2_eq : forall x, mu (fun y => mu (fun z => t2 x y z)) = x.
  Proof.
    intro x.
    set (d := mu (fun y => mu (fun z => t2 x y z))).
    assert (Hout : d = mu (fun z => t2 x d z)).
    { unfold d at 1.
      rewrite (mu_def (fun y => mu (fun z => t2 x y z))) at 1.
      reflexivity. }
    assert (Hin : d = t2 x d d).
    { rewrite Hout at 1.
      rewrite (mu_def (fun z => t2 x d z)) at 1.
      rewrite <- Hout.
      reflexivity. }
    rewrite Hin.
    apply selA.
  Qed.

  (* (iii) Substituting d2 = x under the outer unfolding. *)
  Lemma m2xx_fix : forall x, mu (fun z => t2 x x z) = x.
  Proof.
    intro x.
    pose proof (d2_eq x) as Hd.
    set (d := mu (fun y => mu (fun z => t2 x y z))) in *.
    assert (Hout : d = mu (fun z => t2 x d z)).
    { unfold d at 1.
      rewrite (mu_def (fun y => mu (fun z => t2 x y z))) at 1.
      reflexivity. }
    symmetry.
    rewrite <- Hd at 1.
    rewrite Hout at 1.
    apply mu_ext.
    intro z.
    rewrite Hd.
    reflexivity.
  Qed.

  (* (iv) The star: the left diagonal of m3 equals x.  This was the
     "impossible" half of the old diagonal-bridge wall. *)
  Lemma star_m3 : forall x, mu (fun z => t3 x z z) = x.
  Proof.
    intro x.
    rewrite (mu_ext (fun z => t3 x z z) (fun z => t2 x x z)).
    - apply m2xx_fix.
    - intro z. symmetry. apply bridgeC.
  Qed.

  (* DB2 in full: both sides equal x. *)
  Lemma db2 : forall x,
    mu (fun z => t2 x z z) = mu (fun y => mu (fun z => t2 x y z)).
  Proof.
    intro x.
    rewrite t2_diag, d2_eq.
    reflexivity.
  Qed.

  (* The last man standing. *)
  Definition d3 (x : U) : U := mu (fun y => mu (fun z => t3 x y z)).

  Lemma d3_outer : forall x, d3 x = mu (fun z => t3 x (d3 x) z).
  Proof.
    intro x.
    unfold d3 at 1.
    rewrite (mu_def (fun y => mu (fun z => t3 x y z))) at 1.
    reflexivity.
  Qed.

  Lemma d3_fix : forall x, d3 x = t3 x (d3 x) (d3 x).
  Proof.
    intro x.
    rewrite (d3_outer x) at 1.
    rewrite (mu_def (fun z => t3 x (d3 x) z)) at 1.
    rewrite <- d3_outer.
    reflexivity.
  Qed.

  (* Same regular tree as the pinned fixpoint star_m3, via (C) backwards. *)
  Lemma d3_via_m2 : forall x, d3 x = t2 x x (d3 x).
  Proof.
    intro x.
    rewrite (d3_fix x) at 1.
    symmetry.
    apply bridgeC.
  Qed.

  (* The decisive localization: T3 collapses iff d3 is the identity. *)
  Theorem collapse_iff_d3 :
    (forall x, d3 x = x) <-> (forall x y : U, x = y).
  Proof.
    split.
    - intros H x y.
      assert (Homega : forall a : U, a = mu (fun z : U => z)).
      {
        intro a.
        rewrite <- (H a) at 1.
        rewrite (d3_outer a).
        rewrite (mu_ext (fun z => t3 a (d3 a) z) (fun z => t3 a a z)).
        2: { intro z. rewrite (H a). reflexivity. }
        apply mu_ext.
        intro z.
        apply selB.
      }
      rewrite (Homega x), (Homega y).
      reflexivity.
    - intros H x.
      apply H.
  Qed.

End SelectorTheory.
