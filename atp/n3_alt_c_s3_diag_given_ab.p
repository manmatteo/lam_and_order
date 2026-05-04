% Nonlocal C witness inspired by S3 x = mu z. m3(x,z,z).
% Introduce s with s = m3(b,s,s), then test c=f(s,s).

include('atp/n3_core_axioms.p').

fof(b_fixed, axiom,
    b = f(b,b)).

fof(s3_like, axiom,
    s = m3(b,s,s)).

fof(c_from_s3_diag, axiom,
    c = f(s,s)).

fof(bridge_to_c_s3_diag, conjecture,
    b = c).