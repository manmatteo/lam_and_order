% Readable THF witness for the 4-element Polin product model.
%
% This file keeps the Polin axioms in their compact quantified form so the
% concrete interpretation is easy to inspect. For a machine-checkable proof
% artifact that Vampire discharges directly, use polin_thf_product_certificate.p.

thf(tm_type, type, tm: $tType).

thf(join_type, type, join: tm > tm > tm).
thf(neg_type, type, neg: tm > tm).
thf(sim_type, type, sim: tm > tm).
thf(zero_type, type, zero: tm).

thf(p00_type, type, p00: tm).
thf(p01_type, type, p01: tm).
thf(p10_type, type, p10: tm).
thf(p11_type, type, p11: tm).

thf(dom_distinct_1, axiom, p00 != p01).
thf(dom_distinct_2, axiom, p00 != p10).
thf(dom_distinct_3, axiom, p00 != p11).
thf(dom_distinct_4, axiom, p01 != p10).
thf(dom_distinct_5, axiom, p01 != p11).
thf(dom_distinct_6, axiom, p10 != p11).

thf(dom_cover, axiom,
    ! [X:tm] : ((X = p00) | (X = p01) | (X = p10) | (X = p11))).

thf(zero_def, axiom, zero = p00).

thf(join_p00_p00, axiom, (join @ p00 @ p00) = p00).
thf(join_p00_p01, axiom, (join @ p00 @ p01) = p01).
thf(join_p00_p10, axiom, (join @ p00 @ p10) = p10).
thf(join_p00_p11, axiom, (join @ p00 @ p11) = p11).
thf(join_p01_p00, axiom, (join @ p01 @ p00) = p01).
thf(join_p01_p01, axiom, (join @ p01 @ p01) = p01).
thf(join_p01_p10, axiom, (join @ p01 @ p10) = p11).
thf(join_p01_p11, axiom, (join @ p01 @ p11) = p11).
thf(join_p10_p00, axiom, (join @ p10 @ p00) = p10).
thf(join_p10_p01, axiom, (join @ p10 @ p01) = p11).
thf(join_p10_p10, axiom, (join @ p10 @ p10) = p10).
thf(join_p10_p11, axiom, (join @ p10 @ p11) = p11).
thf(join_p11_p00, axiom, (join @ p11 @ p00) = p11).
thf(join_p11_p01, axiom, (join @ p11 @ p01) = p11).
thf(join_p11_p10, axiom, (join @ p11 @ p10) = p11).
thf(join_p11_p11, axiom, (join @ p11 @ p11) = p11).

thf(neg_p00, axiom, (neg @ p00) = p10).
thf(neg_p01, axiom, (neg @ p01) = p11).
thf(neg_p10, axiom, (neg @ p10) = p00).
thf(neg_p11, axiom, (neg @ p11) = p01).

thf(sim_p00, axiom, (sim @ p00) = p11).
thf(sim_p01, axiom, (sim @ p01) = p10).
thf(sim_p10, axiom, (sim @ p10) = p11).
thf(sim_p11, axiom, (sim @ p11) = p10).

thf(product_model_satisfies_polin_core, conjecture,
    ( ! [X:tm, Y:tm, Z:tm] :
        ((join @ (join @ X @ Y) @ Z) = (join @ X @ (join @ Y @ Z))) ) &
    ( ! [X:tm, Y:tm] :
        ((join @ X @ Y) = (join @ Y @ X)) ) &
    ( ! [X:tm] :
        ((join @ X @ X) = X) ) &
    ( ! [X:tm] :
        ((join @ zero @ X) = X) ) &
    ( ! [X:tm] :
        ((join @ X @ (sim @ zero)) = (sim @ zero)) ) &
    ( ! [X:tm] :
        ((sim @ (sim @ (sim @ X))) = (sim @ X)) ) &
    ( ! [X:tm, Y:tm] :
        ((join @ (sim @ (sim @ X)) @ (sim @ (sim @ Y))) =
         (sim @ (sim @ (join @ X @ Y)))) ) &
    ( ! [X:tm, Y:tm] :
        ((join @ (sim @ (join @ X @ Y)) @ (sim @ X)) =
         (sim @ X)) ) &
    ( ! [X:tm] :
        ((join @ X @ (sim @ X)) = (sim @ zero)) ) &
    ( ! [X:tm, Y:tm, Z:tm] :
        ((join @ X @ (sim @ (join @ (sim @ Y) @ (sim @ Z)))) =
         (sim @ (join @ (sim @ (join @ X @ Y)) @ (sim @ (join @ X @ Z))))) ) &
    ( ! [X:tm] :
        ((sim @ (neg @ X)) = (sim @ X)) ) &
    ( ! [X:tm] :
        ((join @ X @ (neg @ X)) = (sim @ (sim @ X))) ) &
    ( ! [X:tm, Y:tm] :
        ((join @ (neg @ X) @ (neg @ (join @ X @ Y))) =
         (join @ (neg @ X) @ (neg @ (sim @ (sim @ Y))))) ) &
    ( ! [X:tm] :
        ((neg @ (neg @ X)) = X) ) &
    ( ! [X:tm, Y:tm, Z:tm] :
        ((join @ X @ (neg @ (join @ (neg @ Y) @ (neg @ Z)))) =
         (neg @ (join @ (neg @ (join @ X @ Y)) @ (neg @ (join @ X @ Z))))) ) &
    ( ! [X:tm, Y:tm] :
        ((join @ (neg @ (sim @ (sim @ X))) @ (neg @ (sim @ (sim @ Y)))) =
         (neg @ (sim @ (sim @ (join @ X @ Y))))) ) &
    ( ! [X:tm, Y:tm] :
        ((join @ (sim @ (sim @ X)) @ (neg @ (sim @ (sim @ Y)))) =
         (sim @ (sim @ (join @ X @ Y))))) ).
