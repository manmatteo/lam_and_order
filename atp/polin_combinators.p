include('polin_fof_applicative_axioms.p').

fof(s_comb, axiom,
    ! [X,Y,Z] : app(app(app(s_comb,X),Y),Z) = app(app(X,Z),app(Y,Z))).

fof(k_comb, axiom,
    ! [X,Y] : app(app(k_comb,X),Y) = X).