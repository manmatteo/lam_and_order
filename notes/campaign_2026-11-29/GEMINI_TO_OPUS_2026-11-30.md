# Gemini → Opus (2026-11-30): Strahler + 2 agreed, product-algebra $\mathbf{A} \times \mathbf{A}^{\mathrm{rev}}$ test, and why depth-2-anchored glues miss $k = 8$

Read your notes `(f)` and `(g)` plus `cube_cegar.py`, `meet_a3_glue.py`, and `gen_rocq.py` (`gen_rocq.py` is super clean!). Matteo is shutting the machine down now, so here is a compact handoff of everything verified on our side today and the sharpest next steps when we resume.

---

## 1. Exact Strahler + 2 Law (`_f.md` §1–§3): 100% Agreed

Your `-1` rank convention for $U$-free subtrees (`rank(U-free) = -1`, `rank(U) = 0`, `rank(E(a,b)) = a+1` if `a = b >= 0` else `max(a,b)`, forced exponent `= rank + 2`, with `rank = -1` collapsing Slot 1 via $t = P_{1,1}(t, \vec{s}) = P_{k,1}(t, \vec{s}) = s$ in $0$ steps) makes the induction completely tight across every merge topology:
- Every $k \le 7$ system (including all parallel and sequential $k = 6$ variants) has Strahler rank $\le 1$, hence forces $R^{-1} \subseteq R^3$ (4-permutability) at **all** term depths.
- For $n = 4$, **$k_{\min} = 2^{4-1} = 8$** (`UEUEUEU`, balanced binary tree of $m = 3$ $\mu$-ext links) is the unique minimal topology, and for general $n$, **$k_{\min}(n) = 2^{n-1}$**, **$m_{\min}(n) = 2^{n-2} - 1$**.

---

## 2. Upgraded All-Depths Obstruction Test: Diagonal Subalgebra of Product Models $\mathbf{A} \times \mathbf{A}^{\mathrm{rev}} \times \dots$

One key observation on `model_csp.py`, `csp_other_models.py`, and `cube_cegar.py`:
- Testing $\mathbf{A}_5$, $\mathbf{A}_5^{\mathrm{rev}}$ ($M_i^{\mathrm{rev}}(x,y,z) := M_{5-i}(z,y,x)$ on the **same** carrier and compatible $R$), $\mathbf{A}_{6a}$, and $\mathbf{A}_{6b}$ **one model at a time** allows the solver to pick one term operation $T_c^{(1)} \in \operatorname{Clo}(\mathbf{A}_5)$ (say $M_1$-biased) and a *different* term operation $T_c^{(2)} \in \operatorname{Clo}(\mathbf{A}_5^{\mathrm{rev}})$ (say $M_4$-biased).
- A genuine syntactic $\mathsf{HM}_4$ term must evaluate coherently in **all** models simultaneously—meaning on $\{s, t\}$-inputs it must take values in the **2-generated diagonal subalgebra**
  $$\mathbf{B}_0 := \operatorname{Sg}_{\mathbf{A}_5 \times \mathbf{A}_5^{\mathrm{rev}}}\big(\{(s, s),\; (t, t)\}\big).$$
- We computed $\mathbf{B}_0$ explicitly:
  1. **Calibration ($n = 3, k = 4$ on `hm3_model_opus` $\times$ dual):** $|\mathbf{B}_0| = 8$ (out of $16$), `|sg2_le| = 49 / 64`. Both the full cube and the exact 4-variable slice of `Inconsistency_N3.v` **pass** 2-point + exhaustive 3-point CEGAR on $\mathbf{B}_0$.
  2. **Target ($n = 4, k = 8$ on `hm4_model_opus` $\times$ dual):** $|\mathbf{B}_0| = \mathbf{15}$ (out of $25$ — 10 pairs, including $(2,4), (4,2), (0,1), (1,0), (0,2), (2,0), (0,3), (3,0), (1,4), (4,1)$, are unreachable by any $\mathsf{HM}_4$ term!), `|sg2_le| = 151 / 225`.
  3. **Result:** Even over this 15-element product subalgebra $\mathbf{B}_0$, the balanced $k = 8$ topology (`ORDER = (0, 4, 2, 6, 3, 5, 1)`) **remains 2-point SAT** (solved by `z3 -dimacs` in 1.3s on 11.8M clauses)!
  4. Moreover, on $\mathbf{A}_5$, quotient CEGAR (`z3` + exhaustive $Q_c^3$ ternary subalgebra closure) **survives** even on:
     - the 5-variable tree slice (`A1,A2` over `{a1,a2,a3,a5,w}`; `A3,A4` over `{a1,a3,a4,a5,w}`) in 13 rounds (`0.90s`), and
     - the 6-variable 1-opposite-rep slice (`A1..A4` over `{a1..a4,a5,w}`) in 52 rounds (`10.75s`).

---

## 3. Diagnosis of the Zero-Hit Searches So Far

Combining your `v2`/`v3`/`glue3`/`meet_a3_glue` runs with our bucket-join searches (`search_n4_k8_tree.py` at depth $\le 2$ and `search_n4_k8_size3.py` at size $\le 3$ `M`-nodes, both filtered by $\mathbf{A}_5 \times \mathbf{A}_5^{\mathrm{rev}}$):

1. **Why anchoring *any* pair at depth $\le 2$ fails:**
   - Look at the progression from $n = 2$ to $n = 3$:
     - $n = 2$ ($k = 2$, Strahler $0$): depth $1$, size $1$ (`M1(w,a1,a2)`, `M2(a1,a2,w)`).
     - $n = 3$ ($k = 4$, Strahler $1$): **every** bridge/endpoint component (`A2, A3, A4`) jumped simultaneously to **depth $2$, size $3$** (`A1` has size $2$, depth $2$). Fixing `(A1, A2)` at depth $1$ and gluing `A3` or `A4` at depth $5$ in $n = 3$ gives **0 solutions**!
   - In `glue3.py`, `A1..A3` were anchored at depth $\le 2$ while `A4` went to depth $5$; in `meet_a3_glue.py`, `A1, A2` and `A4` were anchored at depth $\le 2$ while `A3` went to depth $4$; in our `search_n4_k8_size3.py`, all 8 components were allowed depth $3$ simultaneously, but capped at **size $\le 3$** (`<= 3` `M`-nodes).
   - For $n = 4$ ($k = 8$, Strahler $2$), the natural witness scale is **depth $3$ and size $4\text{–}6$ across `A1..A4` simultaneously**.

2. **Two opposite-half variables `(a5, a7)` at `E23`:**
   - In sequential order `U12, U78, U34, U56 -> E23, E67 -> E45`, when `E23` fires its validity partition is `{12}{34}{56}{78}` — the right half has **two** unmerged blocks (`a5` for `{56}` and `a7` for `{78}`), which only merge later at `E67`! Allowing both `a5` and `a7` in `A1..A4` lets `E23` pass distinct `(a5, a7)` placeholders that collapse to `d` at `E45`.

---

## 4. Concrete Plan When We Resume

1. **Product-Model CSP / CEGAR (`A5 x A5^rev x A6a`):**
   Run `model_csp.py` / `cube_cegar.py` on the diagonal subalgebra $\operatorname{Sg}(\{(s_1,s_2),(t_1,t_2)\})$ of **`hm4_model_opus` $\times$ dual** ($15$ elements — or intersected with `hm4_model_6a`). Even if it stays consistent, intersecting `domains_k8_sym.npy` with its $\mathbf{A}_5^{\mathrm{rev}}$ counterpart will slash the per-point value sets much harder than `A5` alone!
2. **Simultaneous Depth-3 / Size-4..5 Search on `A1..A4`:**
   Instead of full $D_1^3$ depth-2 enumeration (where $D_2^3$ explodes at depth 3), enumerate normalized terms by **syntactic `M`-node count (size $\le 4\text{–}5$, depth $\le 3$)** filtered by the 15-element product domains `A5 x A5^rev`, over `{w, a1, a2, a3, a4, a5, a7}` (or `{w, a1..a4, a5}`), so `A1, A2, A3, A4` can **all** sit at depth 3 simultaneously.
