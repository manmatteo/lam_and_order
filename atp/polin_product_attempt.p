% Explicit 4-element model certifying satisfiability of the Polin core axioms.
%
% The carrier is the direct product of two 2-element factor models:
% - first factor:  neg(0)=1, neg(1)=0, sim(0)=sim(1)=1
% - second factor: neg(0)=0, neg(1)=1, sim(0)=1, sim(1)=0
%
% We write pIJ for the pair (I,J), use componentwise join=max, and set zero=p00.
% Leo-III is then asked to prove that this interpretation satisfies all axioms
% from paper/polin.tex.

fof(dom_distinct_1, axiom, p00 != p01).
fof(dom_distinct_2, axiom, p00 != p10).
fof(dom_distinct_3, axiom, p00 != p11).
fof(dom_distinct_4, axiom, p01 != p10).
fof(dom_distinct_5, axiom, p01 != p11).
fof(dom_distinct_6, axiom, p10 != p11).

fof(dom_cover, axiom,
    ! [X] : (X = p00 | X = p01 | X = p10 | X = p11)).

fof(zero_def, axiom, zero = p00).

fof(join_p00_p00, axiom, join(p00,p00) = p00).
fof(join_p00_p01, axiom, join(p00,p01) = p01).
fof(join_p00_p10, axiom, join(p00,p10) = p10).
fof(join_p00_p11, axiom, join(p00,p11) = p11).
fof(join_p01_p00, axiom, join(p01,p00) = p01).
fof(join_p01_p01, axiom, join(p01,p01) = p01).
fof(join_p01_p10, axiom, join(p01,p10) = p11).
fof(join_p01_p11, axiom, join(p01,p11) = p11).
fof(join_p10_p00, axiom, join(p10,p00) = p10).
fof(join_p10_p01, axiom, join(p10,p01) = p11).
fof(join_p10_p10, axiom, join(p10,p10) = p10).
fof(join_p10_p11, axiom, join(p10,p11) = p11).
fof(join_p11_p00, axiom, join(p11,p00) = p11).
fof(join_p11_p01, axiom, join(p11,p01) = p11).
fof(join_p11_p10, axiom, join(p11,p10) = p11).
fof(join_p11_p11, axiom, join(p11,p11) = p11).

fof(neg_p00, axiom, neg(p00) = p10).
fof(neg_p01, axiom, neg(p01) = p11).
fof(neg_p10, axiom, neg(p10) = p00).
fof(neg_p11, axiom, neg(p11) = p01).

fof(sim_p00, axiom, sim(p00) = p11).
fof(sim_p01, axiom, sim(p01) = p10).
fof(sim_p10, axiom, sim(p10) = p11).
fof(sim_p11, axiom, sim(p11) = p10).

fof(product_model_satisfies_polin_core, conjecture,
    ( ! [X,Y,Z] : join(join(X,Y),Z) = join(X,join(Y,Z)) ) &
    ( ! [X,Y] : join(X,Y) = join(Y,X) ) &
    ( ! [X] : join(X,X) = X ) &
    ( ! [X] : join(zero,X) = X ) &
    ( ! [X] : join(X,sim(zero)) = sim(zero) ) &
    ( ! [X] : sim(sim(sim(X))) = sim(X) ) &
    ( ! [X,Y] : join(sim(sim(X)),sim(sim(Y))) = sim(sim(join(X,Y))) ) &
    ( ! [X,Y] : join(sim(join(X,Y)),sim(X)) = sim(X) ) &
    ( ! [X] : join(X,sim(X)) = sim(zero) ) &
    ( ! [X,Y,Z] :
        join(X,sim(join(sim(Y),sim(Z)))) =
        sim(join(sim(join(X,Y)),sim(join(X,Z)))) ) &
    ( ! [X] : sim(neg(X)) = sim(X) ) &
    ( ! [X] : join(X,neg(X)) = sim(sim(X)) ) &
    ( ! [X,Y] : join(neg(X),neg(join(X,Y))) = join(neg(X),neg(sim(sim(Y)))) ) &
    ( ! [X] : neg(neg(X)) = X ) &
    ( ! [X,Y,Z] :
        join(X,neg(join(neg(Y),neg(Z)))) =
        neg(join(neg(join(X,Y)),neg(join(X,Z)))) ) &
    ( ! [X,Y] : join(neg(sim(sim(X))),neg(sim(sim(Y)))) = neg(sim(sim(join(X,Y)))) ) &
    ( ! [X,Y] : join(sim(sim(X)),neg(sim(sim(Y)))) = sim(sim(join(X,Y))) )).