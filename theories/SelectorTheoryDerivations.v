(* Derivations and INCONSISTENCY of the selector theory T3 = lambda-beta + (A) + (B) + (C):

     (A)  m2 x y y = x        (B)  m3 x x y = y        (C)  m2 x x y = m3 x y y

   UPDATE (November 2026):
   Notice that (A), (C), (B) are LITERALLY the order-2 Hagemann-Mitschke chain
   (3-permutability) on (m2, m3).  Setting M1 := \xyz.x in the order-3 chain
   collapsed order 3 down to order 2!

   Using Bekic's mutual fixpoint construction (derived from mu_def alone, with
   no extra axiom) we prove the Diagonal Lemma for (m2, m3), hence:

     d3_eq           :  forall x, d3 x = x
     T3_inconsistent :  forall x y : U, x = y.

   Thus T3 is INCONSISTENT (refuting the conjecture in notes/N3_ATTACK_PLAN.md
   §11 that d3 x = x might be underivable).  For a completely sound internal
   version over combinatory lambda-theories (S, K, Y, Y_ext) that avoids
   quantifying mu over the full Rocq function space U -> U, see
   theories/HM_Mu_Results.v (hm2_inconsistent, selector_T3_d3_equals_x). *)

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

  (* ------------------------------------------------------------------ *)
  (* Refutation of T3: Bekic mutual fixpoint + Diagonal Lemma => d3 = x *)
  (* (All mu bodies below are lambda-definable from m2, m3, and mu;     *)
  (*  see theories/HM_Mu_Results.v for the internal S,K,Y proof.)       *)
  (* ------------------------------------------------------------------ *)

  Lemma bekic_mutual_fix :
    forall (F G : U -> U -> U),
      exists A B : U, A = F A B /\ B = G A B.
  Proof.
    intros F G.
    set (A := mu (fun a => F a (mu (fun b => G a b)))).
    set (B := mu (fun b => G A b)).
    exists A, B.
    split.
    - unfold A at 1. rewrite mu_def at 1. reflexivity.
    - unfold B at 1. rewrite mu_def at 1. reflexivity.
  Qed.

  Lemma diagonal_from_T3 :
    forall (f : U -> U -> U),
      mu (fun w => f w w) = mu (fun y => mu (fun z => f y z)).
  Proof.
    intro f.
    set (F := fun a b => mu (fun w => f (t2 w a b) (t2 w a b))).
    set (G := fun a b => mu (fun y => mu (fun z => f (t3 a b y) (t3 a b z)))).
    destruct (bekic_mutual_fix F G) as [A [B [HA HB]]].

    assert (HAB : A = B).
    {
      assert (HAu : A = f (t2 A A B) (t2 A A B)).
      {
        rewrite HA at 1. unfold F.
        rewrite mu_def at 1.
        change (f (t2 (F A B) A B) (t2 (F A B) A B) = f (t2 A A B) (t2 A A B)).
        rewrite <- HA. reflexivity.
      }
      assert (HB1 : B = mu (fun z => f (t3 A B B) (t3 A B z))).
      {
        rewrite HB at 1. unfold G.
        rewrite mu_def at 1.
        change (mu (fun z => f (t3 A B (G A B)) (t3 A B z)) =
                mu (fun z => f (t3 A B B) (t3 A B z))).
        rewrite <- HB. reflexivity.
      }
      assert (HBu : B = f (t3 A B B) (t3 A B B)).
      {
        rewrite HB1 at 1.
        rewrite mu_def at 1.
        rewrite <- HB1.
        reflexivity.
      }
      rewrite HAu at 1. rewrite bridgeC. symmetry. exact HBu.
    }

    transitivity A.
    - rewrite HA. unfold F. rewrite <- HAB.
      apply mu_ext. intro w. rewrite selA. reflexivity.
    - rewrite HAB, HB. unfold G. rewrite <- HAB.
      apply mu_ext. intro y.
      apply mu_ext. intro z.
      rewrite !selB. reflexivity.
  Qed.

  (* The "last man standing" d3 x = x IS provable in T3! *)
  Theorem d3_eq : forall x : U, d3 x = x.
  Proof.
    intro x.
    unfold d3.
    rewrite <- (diagonal_from_T3 (fun y z => t3 x y z)).
    apply star_m3.
  Qed.

  (* Therefore T3 is inconsistent (every model is trivial). *)
  Theorem T3_inconsistent : forall x y : U, x = y.
  Proof.
    apply collapse_iff_d3.
    exact d3_eq.
  Qed.

End SelectorTheory.

Print Assumptions T3_inconsistent.
