(* Hagemann-Mitschke chains force unorderability.

   If an applicative structure contains elements m1, m2, m3 satisfying the
   order-3 chain equations, then every compatible quasiorder is symmetric,
   and hence every compatible partial order is trivial.

   The zigzag, for x R y:

     y = m3 x x y  R  m3 x y y  =  m2 x x y  R  m2 x y y
       = m1 x x y  R  m1 x y y  =  x

   so y R x by transitivity.  The same argument works for chains of any
   length n (each step equation crosses one R-link), so none of the usual
   ordered semantic universes (Scott domains, graph models, filter models,
   stable models, ...) can ever model the chain: their pointwise order is a
   nontrivial compatible partial order.  Any model of the chain, hence any
   consistency proof, must be order-free, i.e. essentially syntactic.

   This file is self-contained and does not depend on Common.v. *)

Section HMUnorderableChain.

  Context {U : Type}.
  Variable app0 : U -> U -> U.
  Variables m1 m2 m3 : U.

  Definition t1 (x y z : U) : U := app0 (app0 (app0 m1 x) y) z.
  Definition t2 (x y z : U) : U := app0 (app0 (app0 m2 x) y) z.
  Definition t3 (x y z : U) : U := app0 (app0 (app0 m3 x) y) z.

  Hypothesis HM_head  : forall x y, t1 x y y = x.
  Hypothesis HM_step1 : forall x y, t1 x x y = t2 x y y.
  Hypothesis HM_step2 : forall x y, t2 x x y = t3 x y y.
  Hypothesis HM_last  : forall x y, t3 x x y = y.

  Variable R : U -> U -> Prop.
  Hypothesis R_trans : forall x y z, R x y -> R y z -> R x z.
  Hypothesis R_app_left  : forall x y c, R x y -> R (app0 x c) (app0 y c).
  Hypothesis R_app_right : forall x y c, R x y -> R (app0 c x) (app0 c y).

  (* Crossing one R-link in the middle argument of a chain operator. *)
  Lemma mid_arg_mono :
    forall m a b x y, R x y -> R (app0 (app0 (app0 m a) x) b) (app0 (app0 (app0 m a) y) b).
  Proof.
    intros m a b x y Hxy.
    apply R_app_left.
    apply R_app_right.
    exact Hxy.
  Qed.

  (* Any compatible quasiorder relating x and y also relates y and x. *)
  Theorem hm3_quasiorder_symmetric : forall x y, R x y -> R y x.
  Proof.
    intros x y Hxy.
    assert (S3 : R (t3 x x y) (t3 x y y)) by (apply mid_arg_mono; exact Hxy).
    rewrite HM_last in S3.
    rewrite <- HM_step2 in S3.
    assert (S2 : R (t2 x x y) (t2 x y y)) by (apply mid_arg_mono; exact Hxy).
    rewrite <- HM_step1 in S2.
    assert (S1 : R (t1 x x y) (t1 x y y)) by (apply mid_arg_mono; exact Hxy).
    rewrite HM_head in S1.
    apply (R_trans _ _ _ S3).
    apply (R_trans _ _ _ S2).
    exact S1.
  Qed.

  Hypothesis R_antisym : forall x y, R x y -> R y x -> x = y.

  (* Every compatible partial order is trivial. *)
  Theorem hm3_partial_order_trivial : forall x y, R x y -> x = y.
  Proof.
    intros x y Hxy.
    apply R_antisym.
    - exact Hxy.
    - apply hm3_quasiorder_symmetric. exact Hxy.
  Qed.

End HMUnorderableChain.
