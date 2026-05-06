% Core equational axioms for Polin algebras from paper/polin.tex.
%
% Signature mapping:
%   x \/ y   -> join(x,y)
%   ~x       -> sim(x)
%   neg x    -> neg(x)
%   0        -> zero

fof(polin_s1, axiom,
    ! [X,Y,Z] : join(join(X,Y),Z) = join(X,join(Y,Z))).

fof(polin_s2, axiom,
    ! [X,Y] : join(X,Y) = join(Y,X)).

fof(polin_s3, axiom,
    ! [X] : join(X,X) = X).

fof(polin_s4, axiom,
    ! [X] : join(zero,X) = X).

fof(polin_s5, axiom,
    ! [X] : join(X,sim(zero)) = sim(zero)).

fof(polin_e1, axiom,
    ! [X] : sim(sim(sim(X))) = sim(X)).

fof(polin_e2, axiom,
    ! [X,Y] : join(sim(sim(X)),sim(sim(Y))) = sim(sim(join(X,Y)))).

fof(polin_e3, axiom,
    ! [X,Y] : join(sim(join(X,Y)),sim(X)) = sim(X)).

fof(polin_e4, axiom,
    ! [X] : join(X,sim(X)) = sim(zero)).

fof(polin_e5, axiom,
    ! [X,Y,Z] :
      join(X,sim(join(sim(Y),sim(Z)))) =
      sim(join(sim(join(X,Y)),sim(join(X,Z))))).

fof(polin_i1, axiom,
    ! [X] : sim(neg(X)) = sim(X)).

fof(polin_i2, axiom,
    ! [X] : join(X,neg(X)) = sim(sim(X))).

fof(polin_i3, axiom,
    ! [X,Y] : join(neg(X),neg(join(X,Y))) = join(neg(X),neg(sim(sim(Y))))).

fof(polin_i4, axiom,
    ! [X] : neg(neg(X)) = X).

fof(polin_i5, axiom,
    ! [X,Y,Z] :
      join(X,neg(join(neg(Y),neg(Z)))) =
      neg(join(neg(join(X,Y)),neg(join(X,Z))))).

fof(polin_i6, axiom,
    ! [X,Y] : join(neg(sim(sim(X))),neg(sim(sim(Y)))) = neg(sim(sim(join(X,Y))))).

fof(polin_i7, axiom,
    ! [X,Y] : join(sim(sim(X)),neg(sim(sim(Y)))) = sim(sim(join(X,Y)))).