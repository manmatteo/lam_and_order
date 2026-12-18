fof(head,  axiom, ![X,Y]: m1(X,Y,Y) = X).
fof(step1, axiom, ![X,Y]: m1(X,X,Y) = m2(X,Y,Y)).
fof(step2, axiom, ![X,Y]: m2(X,X,Y) = m3(X,Y,Y)).
fof(last,  axiom, ![X,Y]: m3(X,X,Y) = Y).
fof(refl,  axiom, ![X]: r(X,X)).
fof(c1, axiom, ![X1,X2,Y1,Y2,Z1,Z2]: ((r(X1,X2) & r(Y1,Y2) & r(Z1,Z2)) => r(m1(X1,Y1,Z1), m1(X2,Y2,Z2)))).
fof(c2, axiom, ![X1,X2,Y1,Y2,Z1,Z2]: ((r(X1,X2) & r(Y1,Y2) & r(Z1,Z2)) => r(m2(X1,Y1,Z1), m2(X2,Y2,Z2)))).
fof(c3, axiom, ![X1,X2,Y1,Y2,Z1,Z2]: ((r(X1,X2) & r(Y1,Y2) & r(Z1,Z2)) => r(m3(X1,Y1,Z1), m3(X2,Y2,Z2)))).
fof(wit1, axiom, r(s,t)).
fof(wit2, axiom, ![C]: ~(r(t,C) & r(C,s))).
