% Core order-3 equation-set axioms in paper-style 1-based indexing.
% m1(x,y,y) = x
% m1(x,x,y) = m2(x,y,y)
% m2(x,x,y) = m3(x,y,y)
% m3(x,x,y) = y

fof(eq_head, axiom,
    ! [X,Y] : m1(X,Y,Y) = X).

fof(eq_step_1, axiom,
    ! [X,Y] : m1(X,X,Y) = m2(X,Y,Y)).

fof(eq_step_2, axiom,
    ! [X,Y] : m2(X,X,Y) = m3(X,Y,Y)).

fof(eq_last, axiom,
    ! [X,Y] : m3(X,X,Y) = Y).