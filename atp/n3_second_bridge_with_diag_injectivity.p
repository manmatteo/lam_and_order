% Ladder step: injectivity of the diagonal image.
% This does not assert uniqueness of diagonal fixed points directly.

fof(b_fixed, axiom,
    b = f(b,b)).

fof(c_fixed, axiom,
    c = f(c,c)).

fof(diag_injective, axiom,
    ! [X,Y] : (f(X,X) = f(Y,Y) => X = Y)).

fof(second_bridge_with_diag_injectivity, conjecture,
    b = c).