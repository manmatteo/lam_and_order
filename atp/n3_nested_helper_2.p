% Open Vampire benchmark for the second nested helper lemma from notes/NEXT_STEPS.md.
% This is not asserted to be true; it is a search target.
%
% Run with:
%   vampire atp/n3_nested_helper_2.p

include('atp/n3_core_axioms.p').

fof(nested_helper_2, conjecture,
    ! [X,Y,Z] : m2(X,m3(Y,Y,Z),Z) = m3(X,Z,Z)).