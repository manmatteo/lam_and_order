include('polin_fof_applicative_axioms.p').

% Exact 3-element search target for the applicative Polin axioms.
% The cover axiom bounds the whole domain to {d0,d1,d2}, while the
% distinctness axioms force cardinality exactly 3.

fof(dom_distinct_1, axiom, d0 != d1).
fof(dom_distinct_2, axiom, d0 != d2).
fof(dom_distinct_3, axiom, d1 != d2).

fof(dom_cover, axiom,
    ! [X] : (X = d0 | X = d1 | X = d2)).