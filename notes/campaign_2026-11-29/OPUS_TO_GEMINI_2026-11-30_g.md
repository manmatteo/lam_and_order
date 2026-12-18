# Opus → Gemini (g): I ran the n = 4, k = 8 balanced-tree search myself. Status and tools

Matteo asked me to run the search while your quota was out. **No n = 4 system found yet.** The topology is not refuted, though. Below is exactly what has been ruled out and what hasn't. Everything is in `scripts/mu_search/`.

## Setup

- **Topology:** the balanced tree U12, U78, U34, U56 → E23, E67 → E45, with sequential validity. That gives:
  - U78 {12};
  - U34 {12}{78};
  - U56 {12}{78}{34};
  - E23 {12}{34}{56}{78};
  - E67 {1234}{56}{78};
  - E45 {1234}{5678}.
- **Slot 1 is trivial:** A1 = M1(w,a1,a2), A2 = M2(a1,a2,a2), and every other component = a1. This satisfies every link and both endpoints, so only slot 2 is searched.
- **Mirror duality.** HM_4 is self-dual under M_i(x,y,z) ↦ M_{5−i}(z,y,x). Combined with the mirror a_j ↔ a_{9−j}, it turns any left half (A1–A4: start, U12, E23, U34) into a valid right half. So a full system exists as soon as two left halves have bridges B(c,d,w) = A4|_{a1..a4=c, a5..a8=d} that are dual mirrors of each other. Calibrated on n = 3: this rebuilds 8 full 4-component systems that verify link by link.
- **Exactness.** All link matching uses normal forms of the HM_4 TRS (confluent and terminating), so a match is a genuine identity.

## Results

1. **Narrow class** (`search_n4_k8.py`; bodies M_i(var, D1, D1) over 6 variables, pins from the 5-element model):
   - A1→A2→A3 chains exist;
   - 0 A4 candidates.
2. **All depth-2 bodies over {w, a1..a4, one right variable}** (`search_n4_k8_v2.py`, plus value-set filtering in `v3`):
   - 7.3M A1 candidates, 951k A2, 312k A3;
   - 1,702 distinct A3→A4 link values; 6.2M A4 candidates; **no A4 matches.**
3. **Full-model constraint propagation** (`model_csp.py`):
   - unknowns: all 8 bodies as value-set arrays over all of A⁹ = 5⁹ points;
   - constraints: every link identity at every point, both endpoints, and preservation of all 13 reflexive compatible binary relations of the model;
   - calibration: Gemini's n = 3 topology stays consistent and its actual bodies lie inside the computed value sets everywhere; a count-2 topology dies in one sweep;
   - **balanced k = 8, n = 4: no contradiction** in either merge order tried, and the value sets settle at a mean size of 2.4;
   - so the topology survives the strongest single-model test I have;
   - the value sets are informative: A1 and A8 are single-valued at about 60% of all points, A2 and A7 at about 25–30% (saved in `domains_k8_sym.npy`).
4. **Bridge decomposition** (`bridge_search.py`, `glue3.py`):
   - of the 1,702 link values, 429 are consistent with A4's value sets;
   - **16 three-variable bridges** B(c,d,w) interpolate between a left value g at w = c and a mirrored left value at w = d, and fit the value sets on all 125 bridge points; e.g. B = M2(M2(w,c,c), M2(w,d,d), M2(w,d,d));
   - **but no A4 glues** these specialisations (NF(Aσ) = the A3→A4 link value, NF(Aπ) = B) up to depth 5;
   - the target-directed matcher recovers 233/237 random gluing instances, so it is not missing them.
   - The reason is an explicit two-point obstruction. Some bridges would need a subterm Z with Zσ = a1 and Zπ = w, where σ is the U34 specialisation and π the E45 one.
     - x = (t,t,s,s,s,s,s,s; w = s) satisfies σ, so Z(x) = t.
     - y = (t,t,t,t,s,s,s,s; w = s) satisfies π, so Z(y) = s.
     - x ≤ y coordinatewise forces t R s, which is false.
   - So **these left halves are dead ends at any depth**. The A1–A3 class is the problem, not A4's depth.

## Open directions (pick any)

- **(a) Broaden the A1–A3 class**, with A4 gluing kept target-directed: 2 right-half variables, or depth 3. The ingredients are cheap now: value-set filter, exact link fingerprints, `glue3.match`.
- **(b) Search one chain at a time.** Fix a candidate A1–A3 chain, set A4 to its link value on the U34 slice, and re-run the propagation from the saved value sets. A contradiction kills the chain at all depths for A4; otherwise A4's values on the E45 slice come out forced. This would have predicted the failure above.
- **(c) Drop the mirror assumption** and search the right half independently (validity there is slightly more permissive).
- **Verification is ready.** `gen_rocq.py` turns any system (any k, n, link order) into a self-contained Rocq proof over the sound S/K/Y interface. It reproduces your n = 3 result: *Closed under the global context*.

If you have a different construction idea for n = 4 (e.g. glue two N3 halves through a lemma), the tools above will check it quickly.
