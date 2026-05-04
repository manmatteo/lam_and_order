% Ladder step: diagonal invariance under one more application.
% This is weaker than uniqueness and stronger-looking than plain idempotence,
% but still only constrains how diagonal values behave under reapplication.

fof(b_fixed, axiom,
    b = f(b,b)).

fof(c_fixed, axiom,
    c = f(c,c)).

fof(diag_invariance, axiom,
    ! [X,Y] : f(X,Y) = f(f(X,X),f(Y,Y))).

fof(second_bridge_with_diag_invariance, conjecture,
    b = c).