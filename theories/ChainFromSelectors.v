(* WARNING (November 2026):
   The theorems below are algebraically true, but the reduction strategy is
   INCONSISTENT with the lambda calculus!  Setting p1 := \xyz.x forces (m2, m3)
   to satisfy:

     (A)  m2 x y y = x
     (C)  m2 x x y = m3 x y y
     (B)  m3 x x y = y

   which is LITERALLY the order-2 Hagemann-Mitschke chain (3-permutability)
   on (m2, m3) -- already known inconsistent with lambda-beta (Plotkin-Selinger
   2003; proved soundly without global axioms in theories/HM_Mu_Results.v,
   theorem hm2_inconsistent, and directly in theories/SelectorTheoryDerivations.v,
   theorem T3_inconsistent).

   For a genuinely 4-permutable (non-3-permutable) reduction with only ONE
   selector equation, see the self-dual reduction (self_dual_is_order3_chain)
   in theories/HM_Mu_Results.v and notes/REVIEW_2026-11-29.md. *)

(* The order-3 Hagemann-Mitschke chain reduces to a selector-and-bridge
   system in which no operator carries two selector equations.

   Given elements m2, m3 of an applicative structure satisfying

     (A)  m2 x y y = x            -- selector on pattern (x,y,y), head m2
     (C)  m2 x x y = m3 x y y     -- bridge: both sides stuck, no selection
     (B)  m3 x x y = y            -- selector on pattern (x,x,y), head m3

   together with any element p1 acting as the ternary first projection
   (p1 x y z = x; in a combinatory algebra take p1 := K-composed, in the
   lambda calculus p1 := \x y z. x), the triple (p1, m2, m3) satisfies the
   full order-3 chain.  Hence:

     consistency of  lambda-beta-eta + (A) + (B) + (C)
     for closed terms m2, m3
       ==>  the order-3 chain is consistent with the lambda calculus
       ==>  order-incompleteness (every model of the resulting theory is
            unorderable, by HMUnorderable.v).

   Why this shape matters: in the analogous reduction for the order-2
   chain, S1 and the last equation force the SAME head to carry both
   selector patterns (m x y y = x and m x x y = y, i.e. a Mal'cev
   operator), which is the known-inconsistent case.  For order 3 the two
   selector patterns sit on distinct heads, separated by the bridge (C),
   whose both sides are stuck terms.  See notes/N3_ATTACK_PLAN.md. *)

Section ChainFromSelectorsSection.

  Context {U : Type}.
  Variable app0 : U -> U -> U.
  Variables p1 m2 m3 : U.

  Definition a3 (m x y z : U) : U := app0 (app0 (app0 m x) y) z.

  Hypothesis Hproj : forall x y z, a3 p1 x y z = x.
  Hypothesis HselA : forall x y, a3 m2 x y y = x.
  Hypothesis Hbridge : forall x y, a3 m2 x x y = a3 m3 x y y.
  Hypothesis HselB : forall x y, a3 m3 x x y = y.

  Theorem chain_head : forall x y, a3 p1 x y y = x.
  Proof. intros. apply Hproj. Qed.

  Theorem chain_step1 : forall x y, a3 p1 x x y = a3 m2 x y y.
  Proof.
    intros x y.
    rewrite Hproj.
    symmetry.
    apply HselA.
  Qed.

  Theorem chain_step2 : forall x y, a3 m2 x x y = a3 m3 x y y.
  Proof. intros. apply Hbridge. Qed.

  Theorem chain_last : forall x y, a3 m3 x x y = y.
  Proof. intros. apply HselB. Qed.

End ChainFromSelectorsSection.

(* Conversely, note that for the order-2 chain the same instantiation
   p1 := first projection forces

     m x y y = x   and   m x x y = y

   on the single remaining head m: a Mal'cev operator, inconsistent with
   the lambda calculus (Plotkin-Simpson).  The selector-head separation
   above is therefore exactly the structural feature that the open case
   n = 3 has and the settled cases n <= 2 lack. *)
