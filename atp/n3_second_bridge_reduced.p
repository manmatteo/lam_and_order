% Reduced form of the second-bridge obstruction extracted from Vampire's
% saturation of n3_nested_witness_ac_given_ab.p.
%
% After using a = b and normalizing the witness equations, the remaining data is
% just that b and c are both diagonal fixed points of f. This benchmark checks
% that b = c is not forced from that alone.

fof(b_fixed, axiom,
    b = f(b,b)).

fof(c_fixed, axiom,
    c = f(c,c)).

fof(second_bridge_reduced, conjecture,
    b = c).