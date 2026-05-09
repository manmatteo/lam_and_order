(* Order Incompleteness for n=2: Higher-order Mal'cev *)

Require Import Common Setoid.
From Stdlib Require Import Lia.

Section N2Scope.
  Context {E2 : EquationSet 2}.
  Local Open Scope eqset_scope.

  (*
    Paper-to-Coq roadmap for N=2:

    1) Build mutually recursive witnesses A,B (via [mutual_fixpoint]) for
         A = μx. f (M1 x A B) (M1 x A B)
         B = μy μz. f (M2 A B y) (M2 A B z)

    2) Show A = B by one-step unfolding and the bridge equation
         M1 A A B = M2 A B B   (instance of Eq_step).

    3) From A = B, derive the diagonal instance
         μx. f x x = μy μz. f y z.
  *)
  Lemma diagonal_from_M2 : forall (f : Tm -> Tm -> Tm),
    (μ x, f x x) = (μ y, μ z, f y z).
  Proof.
    intro f.
    pose (F := fun a b => μ x, f (M[1] @ x @ a @ b) (M[1] @ x @ a @ b)).
    pose (G := fun a b => μ y, μ z, f (M[2] @ a @ b @ y) (M[2] @ a @ b @ z)).
    destruct (mutual_fixpoint F G) as [A [B [HA HB]]].

    (* HAu/HBu are the unfolded forms used in the paper to compare A and B. *)
    assert (HAB : A = B).
    {
      assert (HA1 : A = (μ x, f (M[1] @ x @ A @ B) (M[1] @ x @ A @ B))).
      { rewrite HA at 1. reflexivity. }
      (* A unfolded once: A = f(M1 A A B, M1 A A B). *)
      assert (HAu : A = f (M[1] @ A @ A @ B) (M[1] @ A @ A @ B)).
      {
        rewrite HA1 at 1.
        setoid_rewrite mu_def at 1.
        replace
          (M[1] @ (μ x, f (M[1] @ x @ A @ B) (M[1] @ x @ A @ B)) @ A @ B)
          with (M[1] @ A @ A @ B).
        2: { rewrite <- HA1. reflexivity. }
        reflexivity.
      }

      assert (HB1 : B = (μ z, f (M[2] @ A @ B @ B) (M[2] @ A @ B @ z))).
      {
        rewrite HB at 1.
        unfold G.
        setoid_rewrite mu_def at 1.
        setoid_replace
          (μ y, μ z, f (M[2] @ A @ B @ y) (M[2] @ A @ B @ z))
          with B by (symmetry; exact HB).
        reflexivity.
      }
      (* B unfolded twice: B = f(M2 A B B, M2 A B B). *)
      assert (HBu : B = f (M[2] @ A @ B @ B) (M[2] @ A @ B @ B)).
      {
        rewrite HB1 at 1.
        setoid_rewrite mu_def at 1.
        replace
          (M[2] @ A @ B @ (μ z, f (M[2] @ A @ B @ B) (M[2] @ A @ B @ z)))
          with (M[2] @ A @ B @ B).
        2: { rewrite <- HB1. reflexivity. }
        reflexivity.
      }

      (* The Mal'cev bridge at i=1 (since n=2). *)
      assert (H12 : M[1] @ A @ A @ B = M[2] @ A @ B @ B).
      { apply Eq_step. lia. }
      transitivity (f (M[1] @ A @ A @ B) (M[1] @ A @ A @ B)).
      - exact HAu.
      - transitivity (f (M[2] @ A @ B @ B) (M[2] @ A @ B @ B)).
        + rewrite H12. reflexivity.
        + symmetry. exact HBu.
    }

    (* Final diagonal instance: left branch via M1/Eq_head and A=B,
       right branch via M2/Eq_last and A=B. *)
    transitivity A.
    - rewrite HA.
      setoid_replace (fun x => f x x)
        with (fun x => f (M[1] @ x @ A @ A) (M[1] @ x @ A @ A)).
      2: { intro x0. now rewrite Eq_head. }
      setoid_rewrite HAB.
      reflexivity.
    - rewrite HAB.
      rewrite HB.
      setoid_rewrite <- HAB.
      unfold G.
      setoid_rewrite Eq_last.
      reflexivity.
  Qed.

  Lemma piperno_diagonal_from_M2 : forall (f : Tm -> Tm -> Tm),
    let A := (μ x, f x x) in
    A = (μ z, f A z).
  Proof.
    intro f.
    change ((μ x, f x x) = (μ z, f (μ x, f x x) z)).
    transitivity (μ z, f (μ y, μ z, f y z) z).
    - rewrite diagonal_from_M2.
      apply mu_def.
    - setoid_rewrite <- diagonal_from_M2.
      reflexivity.
  Qed.

  (* Key step lemma for the equation chain:
     For any equation set with n >= 1, and for 1 <= i < n:
     μz M[i] @ x @ x @ z = μz M[i+1] @ x @ z @ z *)
  Lemma step_chain : forall i x,
    1 <= i < 2 ->
    (μ z, M[i] @ x @ x @ z) = (μ z, M[S i] @ x @ z @ z).
  Proof.
    intros i x Hi.
    setoid_rewrite (Eq_step i x); [reflexivity | exact Hi].
  Qed.

  (* The inconsistency proof for N=2.
     Uses [diagonal_from_M2] and the equation chain:
       x = Y,
       Y = μz M1 x x z,
       Y = μz M2 x z z,
       Y = μy μz M2 x y z,
       Y = μz z.
     Therefore μz z = x.
  *)
  Theorem Inconsistency_n2 : forall x, (μ z, z) = x.
  Proof.
    intro x.
    pose (Y := (μ y, μ z, M[1] @ x @ y @ z)).

    assert (HxY : x = Y).
    { unfold Y.
      transitivity (μ z, x).
      - symmetry. apply mu_def.
      - setoid_replace (fun z : Tm => x) with (fun z => M[1] @ x @ z @ z).
        2: { intro z. symmetry. apply Eq_head. }
        rewrite <- (diagonal_from_M2 (fun y z => M[1] @ x @ y @ z)).
        reflexivity. }

    assert (HxY_unfold : x = (μ y, μ z, M[1] @ x @ y @ z)).
    { unfold Y in HxY. exact HxY. }

    assert (HY_M1xx : Y = (μ z, M[1] @ x @ x @ z)).
    { unfold Y.
      rewrite mu_def.
      rewrite (eq_sym HxY_unfold).
      reflexivity. }

    assert (HY_M2zz : Y = (μ z, M[2] @ x @ z @ z)).
    { rewrite HY_M1xx.
      apply (step_chain 1 x).
      lia. }

    assert (HY_M2diag : Y = (μ y, μ z, M[2] @ x @ y @ z)).
    { rewrite HY_M2zz.
      apply (diagonal_from_M2 (fun y z => M[2] @ x @ y @ z)). }

    assert (HY_closed : Y = (μ z, z)).
    { rewrite HY_M2diag.
      rewrite mu_def.
      rewrite <- HY_M2diag.
      rewrite <- HxY.
      setoid_rewrite Eq_last.
      reflexivity. }

    transitivity Y.
    - symmetry. exact HY_closed.
    - symmetry. exact HxY.
  Qed.

End N2Scope.

