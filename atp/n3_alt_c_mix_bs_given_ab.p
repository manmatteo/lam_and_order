% Mixed nonlocal candidate: use an S3-like witness s = m3(b,s,s) but keep b in one slot.
% This avoids immediate collapse to a pure diagonal f(c,c) form.

include('atp/n3_core_axioms.p').

fof(b_fixed, axiom,
    b = f(b,b)).

fof(s3_like, axiom,
    s = m3(b,s,s)).

fof(c_mix_bs, axiom,
    c = f(b,s)).

fof(bridge_to_c_mix_bs, conjecture,
    b = c).