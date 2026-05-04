% Ladder step: combine left and right selector principles on diagonal fixed points.
% This is weaker-looking and more structured than raw uniqueness, but should be
% sufficient because f(b,c) must equal both b and c.

fof(b_fixed, axiom,
    b = f(b,b)).

fof(c_fixed, axiom,
    c = f(c,c)).

fof(diag_left_selector, axiom,
    ! [X,Y] : ((X = f(X,X) & Y = f(Y,Y)) => f(X,Y) = X)).

fof(diag_right_selector, axiom,
    ! [X,Y] : ((X = f(X,X) & Y = f(Y,Y)) => f(X,Y) = Y)).

fof(second_bridge_with_diag_biselect, conjecture,
    b = c).