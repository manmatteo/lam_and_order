% Test whether diagonal idempotence of f is enough to force the second bridge.
% Expected outcome: still counter-satisfiable.

fof(b_fixed, axiom,
    b = f(b,b)).

fof(c_fixed, axiom,
    c = f(c,c)).

fof(diag_idempotence, axiom,
    ! [X] : f(f(X,X),f(X,X)) = f(X,X)).

fof(second_bridge_with_diag_idempotence, conjecture,
    b = c).