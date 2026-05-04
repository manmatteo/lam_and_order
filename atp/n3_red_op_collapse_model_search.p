% Benchmark C: Can the red_op collapse fail? (model-search separation)
%
% Tests whether the chain axioms alone allow a model where the red_op
% collapse does NOT hold, i.e., there exists some x with
% m2(x, m3(x, omega, omega), m3(x, omega, omega)) != omega.
%
% Expected: Satisfiable (the chain axioms do not force the red_op collapse).

fof(chain_head, axiom, ![X,Y] : m1(X,Y,Y) = X).
fof(chain_step1, axiom, ![X,Y] : m1(X,X,Y) = m2(X,Y,Y)).
fof(chain_step2, axiom, ![X,Y] : m2(X,X,Y) = m3(X,Y,Y)).
fof(chain_last, axiom, ![X,Y] : m3(X,X,Y) = Y).

% Negate the red_op collapse: there exists x where it fails
fof(neg_red_op_collapse, axiom,
  m2(witness, m3(witness, omega, omega), m3(witness, omega, omega)) != omega).
