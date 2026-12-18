% HM_4 algebra (4 operators = 5-permutable) with a reflexive compatible r and r(s,t) but no 3-step r-path t -> s.
fof(head,  axiom, ![X,Y]: m1(X,Y,Y) = X).
fof(step1, axiom, ![X,Y]: m1(X,X,Y) = m2(X,Y,Y)).
fof(step2, axiom, ![X,Y]: m2(X,X,Y) = m3(X,Y,Y)).
fof(step3, axiom, ![X,Y]: m3(X,X,Y) = m4(X,Y,Y)).
fof(last,  axiom, ![X,Y]: m4(X,X,Y) = Y).
fof(refl,  axiom, ![X]: r(X,X)).
fof(c1, axiom, ![X1,X2,Y1,Y2,Z1,Z2]: ((r(X1,X2) & r(Y1,Y2) & r(Z1,Z2)) => r(m1(X1,Y1,Z1), m1(X2,Y2,Z2)))).
fof(c2, axiom, ![X1,X2,Y1,Y2,Z1,Z2]: ((r(X1,X2) & r(Y1,Y2) & r(Z1,Z2)) => r(m2(X1,Y1,Z1), m2(X2,Y2,Z2)))).
fof(c3, axiom, ![X1,X2,Y1,Y2,Z1,Z2]: ((r(X1,X2) & r(Y1,Y2) & r(Z1,Z2)) => r(m3(X1,Y1,Z1), m3(X2,Y2,Z2)))).
fof(c4, axiom, ![X1,X2,Y1,Y2,Z1,Z2]: ((r(X1,X2) & r(Y1,Y2) & r(Z1,Z2)) => r(m4(X1,Y1,Z1), m4(X2,Y2,Z2)))).
fof(wit1, axiom, r(s,t)).
fof(wit2, axiom, ![C,D]: ~(r(t,C) & r(C,D) & r(D,s))).
fof(six, axiom, (s != t & s != e1 & s != e2 & s != e3 & s != e4 & t != e1 & t != e2 & t != e3 & t != e4 & e1 != e2 & e1 != e3 & e1 != e4 & e2 != e3 & e2 != e4 & e3 != e4)).
