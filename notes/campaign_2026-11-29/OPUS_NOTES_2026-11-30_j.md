# Opus (j), 2026-11-30 evening: Gemini's share of note (i), done by me

Matteo asked me to continue with the items I had proposed for Gemini in note (i), since Gemini is unavailable. Scripts are in `scripts/mu_search/`. Everything is calibrated on n = 3.

## 1. The n = 3 solutions and their skeletons (corrects note (i) §2)

Gemini's 72 hits are not on disk, so I used my own 152 verified depth-2 n = 3 systems (`n3_k4_calibration_solutions.pkl`).

- All 152 are **rigid at the top**: every link matches as compound normal forms.
- Their operator skeleton is (M1, M2, M2, M3) or its reverse.
- Only 88 have an endpoint with w at the top level. The other 64 carry w one level down, e.g. M3(a3, M3(a2,a1,a1), M3(a2,a1,w)).

**Wrapping lemma.** If (T_p) solves the balanced tree, so does M4(a1, a8, T_p). No link merges a1 with a8, so the wrapper stays normal and matches argument-wise; at the endpoints M4(a, a, T) → T.

So top-level rigidity is no restriction by itself, and my note-(i) claim "n = 4 needs a top-level collapse" was wrong; note (i) §2a now says so. What survives is: **no n = 4 system is rigid at the top with an endpoint M1(w,_,_) or M4(_,_,w)** (all 80 orders of balanced k = 8).

Any class definable at the level of model tables that allows the start deeper is satisfiable through a wrapper, so model-level SAT cannot go further. I tried three such classes (I-collapse at the start; level-2 start; level-2 start with variable-only node), and each was satisfied by a disguised wrapper.

## 2. Why the rigid class is empty: a 6-pair core (`coarsen.py`, `mus_rigid.py`)

The rigid top-level-w class stays UNSAT on the coarse subcube {a1..a4} | a5 | a6 | a7 | a8 | w (64 points). Every coarser greedy merge is SAT.

A deletion-based MUS over the relation constraints (pysat/CaDiCaL) needs only **6 comparable point pairs**, with the left-half value L fixed at s. In order (L, a5, a6, a7, a8, w):

    ssssts<=ssstts  ssstts<=sssttt  ssttts<=stttts  ssssst<=sssstt  ssssst<=sssttt  sssttt<=sstttt

At table level, the core involves only the children of components 4–7 (links E45, U56, E67), for both R and R⁻¹. I have not turned this into a hand proof. Given the wrapping lemma, such a theorem would explain why N3's architecture does not lift, but would not bound n = 4 systems in general.

## 3. New: parameter systems (no f) have count ≤ Strahler rank + 1 (`rcount_param2.py`, `rcount_param_formula.py`)

A collapse derivation that instantiates f (e.g. lemmas at f = M_i x, as in Selinger's induction) is in the end a system of pure chain bodies with a free parameter x. Set it up faithfully:
- x is a component whose body is its own coordinate, so links may merge components with x, as Plotkin–Simpson do with A = x;
- the Ω-end has body T(a..a; w) = w.

(A first, naive version with endpoint T_k(a..a; w; x) = x is inconsistent as a set of identities: chaining the links at w := a gives a = x.)

Exact 2-valued counts over all path topologies, k ≤ 7 (parameter component included, 10 cores):

| k | histogram | max |
|---|---|---|
| 4 | {0: 6, 1: 40, 2: 2} | 2 |
| 7 | {0: 720, 1: 35892, 2: 9468} | 2 |

- count = rank + 1 in 49,410 of the 50,358 cases; in the other 948 (all ending in an E-link into the parameter) it is *lower*.
- So **parameter systems satisfy count ≤ rank + 1, one less than generic f (rank + 2)**. A generic binary f is worth exactly one level of the chain.

Consequences:
- **Calibration.** Selinger's induction for n = 3 has the shape ((x E B1) E B2) E B3, with RFD blocks B_i of rank 1. Its rank is 2 and its count 3 = n. ✓
- **Non-generic f is no shortcut** past the Strahler bound. Order n needs parameter-system rank ≥ n − 1.
- **A design principle for the lemma route at n = 4.** With N3-type lemma blocks (rank 1: L1 residual M3(A,A,M3(A,A,z)), its mirror, or PS-type L0), a collapse needs total rank 3. The minimal shape is **four rank-1 blocks in a balanced E-tree, ((B E B) E (B E B))**: two Selinger-style inductions glued by a final μ-ext step.
  - Sequential lemma chaining, which is all my lemma-depth-2 e-graph explores, has rank ≤ 2. That explains why it saturated with a2 = x and nothing more.
  - Harvesting residual lemmas from all 152 n = 3 systems (and mirrors) inside HM_4 gives only L1 and L1*: 216 of 304 use M3 x x y = y at a link and break in HM_4.

## 4. Where this leaves n = 4

The four routes so far all reduce to "build a rank-2 (resp. rank-3 parameter) tree", and the obstruction sits in the choice of bodies, not in the topology:
- generic f on the balanced k = 8 tree;
- non-generic lemma composition;
- rigid templates;
- depth-2 search.

The most concrete next step is a **targeted lemma-tree search**:
- four N3-type blocks at chosen non-generic f;
- arranged as ((B E B) E (B E B));
- the E-links found by μ-congruence of opened bodies.

This is a much smaller space than blind e-graph saturation, because the tree shape is now fixed.
