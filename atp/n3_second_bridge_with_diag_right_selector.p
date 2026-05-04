% Ladder step: among diagonal fixed points, f selects its right argument.
% By itself this should still be too weak to force equality.

fof(b_fixed, axiom,
    b = f(b,b)).

fof(c_fixed, axiom,
    c = f(c,c)).

fof(diag_right_selector, axiom,
    ! [X,Y] : ((X = f(X,X) & Y = f(Y,Y)) => f(X,Y) = Y)).

fof(second_bridge_with_diag_right_selector, conjecture,
    b = c).