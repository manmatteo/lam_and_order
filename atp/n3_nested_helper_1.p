% Open Vampire benchmark for the first nested helper lemma from notes/NEXT_STEPS.md.
% This is not asserted to be true; it is a search target.
%
% Run with:
%   vampire atp/n3_nested_helper_1.p

include('atp/n3_core_axioms.p').

fof(nested_helper_1, conjecture,
    ! [X,Y,Z] : m1(m2(X,X,Z),m2(X,X,Z),Y) = m2(X,Y,Y)).