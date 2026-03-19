(* Order Incompleteness for n=1: Mal'cev condition *)

Require Import Common.


Section N1Scope.
  Context {E1 : EquationSet 1}.
  Local Open Scope eqset_scope.

  Hint Extern 1 (_ = _) => setoid_rewrite <- mu_def : fold.
  Hint Extern 1 (_ = _) => setoid_rewrite mu_def : unfold.
  Hint Extern 1 (_ = _) => rewrite Eq_head : fold.
  Hint Extern 1 (_ = _) => setoid_rewrite Eq_last : fold.
  Hint Extern 1 (_ = _) => fold_mu : fold.
  Hint Resolve Eq_head : fold.

  Theorem Inconsistency_auto : forall x, (μ z, z) = x.
  Proof.
    intro x.
    pose (A := fun y => μ z, M[1] @ x @ y @ z).
    transitivity (μ z, M[1] @ x @ (M[1] @ x @ (μ x, A x) @ A (μ x, A x)) @ z).
    - info_auto with fold.
    - unfold A. info_auto with fold unfold.
  Qed.

  Theorem Inconsistency : forall x, (μ z, z) = x.
  Proof.
    intro x.
    pose (A := fun y => μ z, M[1] @ x @ y @ z).
    pose (B := fun y => fun z => M[1] @ x @ y @ z).

    assert (HA := mu_def A).
    assert (HB := fun y => mu_def (B y)).

    transitivity (M[1] @ x @ (μ y, μ z, M[1] @ x @ y @ z) @ (μ y, μ z, M[1] @ x @ y @ z)).

    - setoid_replace (fun (z: Tm) => z) with (fun z => M[1] @ x @ x @ z)
        by (intro; now rewrite Eq_last).

      setoid_replace x with (M[1] @ x @ (mu A) @ (mu A))
      at 2 by now rewrite (Eq_head x (mu A)).

      setoid_rewrite mu_def at 3.

      unfold A.
      setoid_rewrite <- mu_def.
      fold_mu.
      setoid_rewrite mu_def.
      fold_mu.
      simple apply @eq_refl.

    - info_auto with fold unfold.
  Qed.

  Theorem Inconsistency2 : forall x, (μ z, z) = x.
  Proof.
    intro x.
    pose (A := fun y => μ z, M[1] @ x @ y @ z).
    pose (B := fun y => fun z => M[1] @ x @ y @ z).

    assert (HA := mu_def A).
    assert (HB := fun y => mu_def (B y)).

    setoid_replace (fun (z: Tm) => z) with (fun z => M[1] @ x @ x @ z)
      by (intro; now rewrite Eq_last).

    setoid_replace x with
      (M[1] @ x @ (μ y, μ z, M[1] @ x @ y @ z) @
             (μ y, μ z, M[1] @ x @ y @ z))
    at 2 by now rewrite (Eq_head x (μ y, μ z, M[1] @ x @ y @ z)).
    setoid_rewrite mu_def at 4.
    rewrite <- mu_def.
    repeat fold_mu.
    rewrite <- (Eq_head x (μ y, μ z, M[1] @ x @ y @ z)) at 1.
    setoid_rewrite mu_def at 5.
    rewrite <- mu_def.
    apply mu_def.
  Qed.

  Theorem Inconsistency_n1 : forall x, (μ z, z) = x.
  Proof.
    intro x.
    setoid_replace (fun (z : Tm) => z) with (fun z => M[1] @ x @ x @ z)
      by (intro; now rewrite Eq_last).
    setoid_replace x with
      (M[1] @ x @ (μ y, μ z, M[1] @ x @ y @ z) @
             (μ y, μ z, M[1] @ x @ y @ z))
    at 2 by now rewrite Eq_head.
    setoid_rewrite mu_def at 4.
    rewrite <- mu_def.
    repeat fold_mu.
    rewrite <- (Eq_head x (μ y, μ z, M[1] @ x @ y @ z)) at 1.
    setoid_rewrite mu_def at 5.
    rewrite <- mu_def.
    apply mu_def.
  Qed.
End N1Scope.
