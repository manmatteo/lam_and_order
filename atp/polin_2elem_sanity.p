% Explicit 2-element sanity witness for the original algebraic Polin axioms.
%
% This is the first 2-element factor mentioned in polin_product_attempt.p:
% - carrier {p0, p1}
% - join is max with zero = p0
% - neg swaps p0 and p1
% - sim is constant p1

fof(dom_distinct_1, axiom, p0 != p1).

fof(dom_cover, axiom,
    ! [X] : (X = p0 | X = p1)).

fof(zero_def, axiom, zero = p0).

fof(join_p0_p0, axiom, join(p0,p0) = p0).
fof(join_p0_p1, axiom, join(p0,p1) = p1).
fof(join_p1_p0, axiom, join(p1,p0) = p1).
fof(join_p1_p1, axiom, join(p1,p1) = p1).

fof(neg_p0, axiom, neg(p0) = p1).
fof(neg_p1, axiom, neg(p1) = p0).

fof(sim_p0, axiom, sim(p0) = p1).
fof(sim_p1, axiom, sim(p1) = p1).

fof(two_elem_model_satisfies_polin_core, conjecture,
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