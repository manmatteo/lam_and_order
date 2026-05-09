(* Common definitions and utilities for Order Incompleteness proofs *)

Require Import Relation_Definitions Setoid Morphisms.
From Stdlib Require Import Lia.

Parameter Tm: Type.
Parameter mu : (Tm -> Tm) -> Tm.
Parameter app : Tm -> Tm -> Tm.

Notation "'μ' x , t" := (mu (fun x => t))
  (at level 200, x binder, right associativity).
Notation "s @ t" := (app s t)
  (at level 20, left associativity).

Declare Scope eqset_scope.
Delimit Scope eqset_scope with eqs.

Class EquationSet (n : nat) := {
  M_ : nat -> Tm;
  Eq_head : forall x y, M_ 1 @ x @ y @ y = x;
  Eq_step : forall i x y,
      1 <= i < n ->
      M_ i @ x @ x @ y = M_ (S i) @ x @ y @ y;
  Eq_last : forall x y, M_ n @ x @ x @ y = y
}.

Notation "M[ i ]" := (M_ i)
  (at level 2, format "M[ i ]") : eqset_scope.

Parameter mu_def : forall f, (μ x, f x) = (f (μ x, f x)).

Parameter mutual_fixpoint :
  forall (F G : Tm -> Tm -> Tm),
    exists A B, A = F A B /\ B = G A B.

Parameter mutual_fixpoint_poly :
  forall (X : Type) (F : Tm -> X -> Tm) (G : Tm -> X -> X),
    exists A x, A = F A x /\ x = G A x.

Parameter functional_extensionality : forall (t : Tm -> Tm) u,
    (forall x, t x = u x) -> t = u.

Instance mu_morphism : Proper (pointwise_relation Tm eq ==> eq) mu.
  intros t u H.
  now rewrite (functional_extensionality t u H).
Qed.

Ltac fold_mu :=
  match goal with
  | |- context [mu ?f] =>  rewrite <- (mu_def f)
  end.

Lemma mutual_fixpoint3 :
  forall (F G H : Tm -> Tm -> Tm -> Tm),
    exists A B C,
      A = F A B C /\ B = G A B C /\ C = H A B C.
Proof.
  intros F G H.
  set (F' := fun a (p : Tm * Tm) =>
               match p with
               | (b, c) => F a b c
               end).
  set (G' := fun a (p : Tm * Tm) =>
               match p with
               | (b, c) => (G a b c, H a b c)
               end).
  destruct (mutual_fixpoint_poly (Tm * Tm) F' G') as [A [p [HA Hp]]].
  destruct p as [B C].
  cbn in HA, Hp.
  assert (HB : B = G A B C).
  { apply (f_equal fst) in Hp. exact Hp. }
  assert (HC : C = H A B C).
  { apply (f_equal snd) in Hp. exact Hp. }
  exists A, B, C.
  split.
  - exact HA.
  - split.
    + exact HB.
    + exact HC.
Qed.
