% Helper 2 collapses immediately by eq_last to the simpler target below.
% If this problem is counter-satisfiable, then helper 2 cannot follow from the
% bare n=3 equation-set axioms alone.
%
% Run with:
%   vampire atp/n3_nested_helper_2_simplified.p

include('atp/n3_core_axioms.p').

fof(nested_helper_2_simplified, conjecture,
    ! [X,Z] : m2(X,Z,Z) = m3(X,Z,Z)).