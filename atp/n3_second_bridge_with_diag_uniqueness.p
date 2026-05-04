% Test a stronger surrogate principle: diagonal fixed points of f are unique.
% If this proves b = c, then Vampire has identified the precise kind of extra
% ingredient needed beyond the bare n=3 equational core.

fof(b_fixed, axiom,
    b = f(b,b)).

fof(c_fixed, axiom,
    c = f(c,c)).

fof(diag_uniqueness, axiom,
    ! [X,Y] : ((X = f(X,X) & Y = f(Y,Y)) => X = Y)).

fof(second_bridge_with_diag_uniqueness, conjecture,
    b = c).