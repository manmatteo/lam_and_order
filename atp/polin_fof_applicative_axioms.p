% First-order applicative encoding of the Polin axioms from paper/polin.tex.
%
% Signature mapping:
%   x \/ y   -> app(app(join, x), y)
%   ~x       -> app(sim, x)
%   neg x    -> app(neg, x)
%   0        -> zero
%
% Plain FOF/TPTP has no local term macros, so the usual shorthands
%   J(X,Y) := app(app(join, X), Y)
%   S(X)   := app(sim, X)
%   N(X)   := app(neg, X)
% are only documented here and expanded inline below.

fof(polin_s1, axiom,
    ! [X,Y,Z] : app(app(join,app(app(join,X),Y)),Z) =
                app(app(join,X),app(app(join,Y),Z))).

fof(polin_s2, axiom,
    ! [X,Y] : app(app(join,X),Y) = app(app(join,Y),X)).

fof(polin_s3, axiom,
    ! [X] : app(app(join,X),X) = X).

fof(polin_s4, axiom,
    ! [X] : app(app(join,zero),X) = X).

fof(polin_s5, axiom,
    ! [X] : app(app(join,X),app(sim,zero)) = app(sim,zero)).

fof(polin_e1, axiom,
    ! [X] : app(sim,app(sim,app(sim,X))) = app(sim,X)).

fof(polin_e2, axiom,
    ! [X,Y] : app(app(join,app(sim,app(sim,X))),app(sim,app(sim,Y))) =
              app(sim,app(sim,app(app(join,X),Y)))).

fof(polin_e3, axiom,
    ! [X,Y] : app(app(join,app(sim,app(app(join,X),Y))),app(sim,X)) =
              app(sim,X)).

fof(polin_e4, axiom,
    ! [X] : app(app(join,X),app(sim,X)) = app(sim,zero)).

fof(polin_e5, axiom,
    ! [X,Y,Z] :
      app(app(join,X),app(sim,app(app(join,app(sim,Y)),app(sim,Z)))) =
      app(sim,app(app(join,app(sim,app(app(join,X),Y))),
                       app(sim,app(app(join,X),Z))))).

fof(polin_i1, axiom,
    ! [X] : app(sim,app(neg,X)) = app(sim,X)).

fof(polin_i2, axiom,
    ! [X] : app(app(join,X),app(neg,X)) = app(sim,app(sim,X))).

fof(polin_i3, axiom,
    ! [X,Y] : app(app(join,app(neg,X)),app(neg,app(app(join,X),Y))) =
              app(app(join,app(neg,X)),app(neg,app(sim,app(sim,Y))))).

fof(polin_i4, axiom,
    ! [X] : app(neg,app(neg,X)) = X).

fof(polin_i5, axiom,
    ! [X,Y,Z] :
      app(app(join,X),app(neg,app(app(join,app(neg,Y)),app(neg,Z)))) =
      app(neg,app(app(join,app(neg,app(app(join,X),Y))),
                       app(neg,app(app(join,X),Z))))).

fof(polin_i6, axiom,
    ! [X,Y] : app(app(join,app(neg,app(sim,app(sim,X)))),
                           app(neg,app(sim,app(sim,Y)))) =
              app(neg,app(sim,app(sim,app(app(join,X),Y))))).

fof(polin_i7, axiom,
    ! [X,Y] : app(app(join,app(sim,app(sim,X))),app(neg,app(sim,app(sim,Y)))) =
              app(sim,app(sim,app(app(join,X),Y)))).