% Higher-order THF encoding of the Polin axioms from paper/polin.tex.
%
% This keeps the original algebraic signature and only curries it:
%   join : tm > tm > tm
%   neg  : tm > tm
%   sim  : tm > tm
%   zero : tm

thf(tm_type, type, tm: $tType).

thf(join_type, type, join: tm > tm > tm).
thf(neg_type, type, neg: tm > tm).
thf(sim_type, type, sim: tm > tm).
thf(zero_type, type, zero: tm).

thf(polin_s1, axiom,
    ! [X:tm, Y:tm, Z:tm] :
      (((join @ (join @ X @ Y) @ Z) = (join @ X @ (join @ Y @ Z))))) .

thf(polin_s2, axiom,
    ! [X:tm, Y:tm] :
      (((join @ X @ Y) = (join @ Y @ X)))).

thf(polin_s3, axiom,
    ! [X:tm] :
      (((join @ X @ X) = X))).

thf(polin_s4, axiom,
    ! [X:tm] :
      (((join @ zero @ X) = X))).

thf(polin_s5, axiom,
    ! [X:tm] :
      (((join @ X @ (sim @ zero)) = (sim @ zero)))).

thf(polin_e1, axiom,
    ! [X:tm] :
      (((sim @ (sim @ (sim @ X))) = (sim @ X)))).

thf(polin_e2, axiom,
    ! [X:tm, Y:tm] :
      (((join @ (sim @ (sim @ X)) @ (sim @ (sim @ Y))) =
        (sim @ (sim @ (join @ X @ Y)))))).

thf(polin_e3, axiom,
    ! [X:tm, Y:tm] :
      (((join @ (sim @ (join @ X @ Y)) @ (sim @ X)) =
        (sim @ X)))).

thf(polin_e4, axiom,
    ! [X:tm] :
      (((join @ X @ (sim @ X)) = (sim @ zero)))).

thf(polin_e5, axiom,
    ! [X:tm, Y:tm, Z:tm] :
      (((join @ X @ (sim @ (join @ (sim @ Y) @ (sim @ Z)))) =
        (sim @ (join @ (sim @ (join @ X @ Y)) @ (sim @ (join @ X @ Z))))))).

thf(polin_i1, axiom,
    ! [X:tm] :
      (((sim @ (neg @ X)) = (sim @ X)))).

thf(polin_i2, axiom,
    ! [X:tm] :
  (((join @ X @ (neg @ X)) = (sim @ (sim @ X))))).

thf(polin_i3, axiom,
    ! [X:tm, Y:tm] :
      (((join @ (neg @ X) @ (neg @ (join @ X @ Y))) =
        (join @ (neg @ X) @ (neg @ (sim @ (sim @ Y))))))).

thf(polin_i4, axiom,
    ! [X:tm] :
      (((neg @ (neg @ X)) = X))).

thf(polin_i5, axiom,
    ! [X:tm, Y:tm, Z:tm] :
      (((join @ X @ (neg @ (join @ (neg @ Y) @ (neg @ Z)))) =
        (neg @ (join @ (neg @ (join @ X @ Y)) @ (neg @ (join @ X @ Z))))))).

thf(polin_i6, axiom,
    ! [X:tm, Y:tm] :
      (((join @ (neg @ (sim @ (sim @ X))) @ (neg @ (sim @ (sim @ Y)))) =
        (neg @ (sim @ (sim @ (join @ X @ Y))))))).

thf(polin_i7, axiom,
    ! [X:tm, Y:tm] :
      (((join @ (sim @ (sim @ X)) @ (neg @ (sim @ (sim @ Y)))) =
        (sim @ (sim @ (join @ X @ Y)))))).