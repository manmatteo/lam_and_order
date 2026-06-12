(* Audit: is the axiom base of Common.v consistent?
   This file derives False from mutual_fixpoint_poly alone. *)

Require Import Common.

Lemma audit_false : False.
Proof.
  destruct (mutual_fixpoint_poly bool (fun a _ => a) (fun _ b => negb b))
    as [A [x [_ Hx]]].
  destruct x; discriminate Hx.
Qed.

(* Consequence: every statement in this development is provable. *)
Lemma audit_anything : forall (P : Prop), P.
Proof. intros P. destruct audit_false. Qed.
