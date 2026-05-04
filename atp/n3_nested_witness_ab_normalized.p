% Same first-bridge benchmark, but with the two witness equations already
% normalized by hand using the core axioms. This serves as a check that the
% algebraic normalization is consistent with Vampire's search.

include('atp/n3_core_axioms.p').

fof(a_witness_normalized, axiom,
    a = f(m2(a,b,b),m2(a,b,b))).

fof(b_witness_normalized, axiom,
    b = f(m2(a,b,b),m2(a,b,b))).

fof(first_bridge_normalized, conjecture,
    a = b).