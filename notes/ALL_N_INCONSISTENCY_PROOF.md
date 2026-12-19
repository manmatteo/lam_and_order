# Inconsistency of $n$-Permutability for All $n$ in Untyped $\lambda\beta$-Theories

This note gives a self-contained mathematical proof of our main result — mechanized axiom-free in Rocq 9.1.1 in [`theories/Inconsistency_AllN.v`](../theories/Inconsistency_AllN.v) — that **every congruence $(n+1)$-permutable Mal'cev condition (order-$n$ Hagemann–Mitschke chain, for all $n \ge 1$) is inconsistent with every non-trivial untyped $\lambda\beta$-theory**.

---

## 1. Main Theorem and Context

> **Theorem (`hm_all_n_inconsistent`, [`theories/Inconsistency_AllN.v`](../theories/Inconsistency_AllN.v)).**
> Let $(U, @, S, K, Y)$ be an applicative structure satisfying the combinatory laws
> $$K\,x\,y = x, \qquad S\,x\,y\,z = (x\,z)\,(y\,z), \qquad Y\,f = f\,(Y\,f), \qquad (\forall x.\, f\,x = g\,x) \implies Y\,f = Y\,g.$$
> Let $n \ge 1$, and suppose $U$ admits ternary operators $M_1, \dots, M_n \in U$ satisfying the **order-$n$ Hagemann–Mitschke chain** (characterizing congruence **$(n+1)$-permutability**, denoted $T_{n+1}$ in Salibra's notation):
> $$
> \begin{aligned}
> M_1(x, y, y) &= x && \text{(head)}, \\
> M_i(x, x, y) &= M_{i+1}(x, y, y) && (1 \le i < n,\;\; \text{interior steps}), \\
> M_n(x, x, y) &= y && \text{(last)}.
> \end{aligned}
> $$
> Then $U$ is trivial: $\forall x, y \in U,\; x = y$.

- **Soundness for every $\lambda\beta$-theory:** Any $\lambda\beta$-theory $T$ (without $\eta$) models $(U, @, S, K, Y)$ via its open term model $U = \Lambda / {=_T}$ with $Y := [\lambda f.\, Y_{\mathrm{Curry}}(\lambda x.\, f\,x)]$; `Y_ext` is an immediate consequence of the $\xi$-rule.
- **Historical progression:**
  - $n = 1$ (2-permutability / Mal'cev): Plotkin–Simpson (see Selinger, *TCS* 2003).
  - $n = 2$ (3-permutability / $T_3$): Plotkin–Selinger (Selinger, *TCS* 2003).
  - $n = 3$ (4-permutability / $T_4$): Refuted via a 4-component depth-2 hybrid Bekić witness ([`theories/Inconsistency_N3.v`](../theories/Inconsistency_N3.v); see [`notes/N3_PROOF_AND_METHODOLOGY.md`](N3_PROOF_AND_METHODOLOGY.md)).
  - **$n = 4$ (5-permutability / $T_5$) and all $n \ge 1$:** Resolved here in full generality ([`theories/Inconsistency_N4.v`](../theories/Inconsistency_N4.v), [`theories/Inconsistency_AllN.v`](../theories/Inconsistency_AllN.v)).
- **Tightness against the Strahler $+2$ lower bound:** In [`scripts/mu_search/rcount_strahler.py`](../scripts/mu_search/rcount_strahler.py) we proved via 2-valued relational BFS that any generic-$f$ hybrid Bekić proof of Residual-Free Diagonal for order $n$ requires at least $k \ge 2^{n-1}$ components and $2^{n-2} - 1$ `Y_ext` links. Our inductive construction uses **exactly $k = 2^{n-1}$ components** arranged as a complete balanced binary tree of depth $d = n - 1$, matching the lower bound tightly for every $n \ge 1$.
- **Zero-axiom verification:** Compiling [`theories/Inconsistency_AllN.v`](../theories/Inconsistency_AllN.v) in Rocq 9.1.1 produces `Print Assumptions hm_all_n_rfd` and `Print Assumptions hm_all_n_inconsistent` both equal to `Closed under the global context` (0 axioms, 0 warnings).

---

## 2. The Core Structural Insight: The Interior-Only Invariant

Why did earlier attempts to scale the $n = 3$ proof (`Inconsistency_N3.v`) to $n = 4$ stall?
In `Inconsistency_N3.v`, the 4-component witness uses the boundary axiom $M_1(x, y, y) = x$ *inside* its unfolding link $U_{34}$ (and its mirror uses $M_3(x, x, y) = y$ inside $U_{12}$). That breaks operator shifting $M_i \mapsto M_{i+1}$ when moving from order $n-1$ to order $n$.

However, when inspecting all 72 depth-2 witnesses for $n = 3$ produced by [`mitm_bekic.py`](../scripts/mu_search/mitm_bekic.py) (`--n 3 --full`), witness `[64]` stood out:
$$
\begin{aligned}
W^{(3)}_1 &= M_1\big(M_1(w, a_1, a_3),\; M_2(a_1, a_3, a_3),\; M_2(a_2, a_3, a_3)\big), \\
W^{(3)}_2 &= M_2\big(M_2(a_1, a_3, a_3),\; M_2(a_2, a_3, a_3),\; M_2(w, a_3, a_3)\big), \\
W^{(3)}_3 &= M_3\big(M_2(a_1, a_3, a_3),\; M_2(w, a_3, a_3),\; M_2(w, a_3, a_4)\big), \\
W^{(3)}_4 &= M_3\big(M_2(a_1, a_3, a_3),\; a_3,\; M_3(a_3, a_4, w)\big).
\end{aligned}
$$
Observe three remarkable properties of $W^{(3)}$:
1. **Interior-only links:** Every link ($U_{12}$, $E_{23}$, $U_{34}$) uses **only** the interior step laws $M_i(x, x, y) = M_{i+1}(x, y, y)$ and idempotency $M_i(x, x, x) = x$. Neither boundary law ($M_1(x,y,y)=x$ nor $M_3(x,x,y)=y$) is used anywhere inside $U_{12}, E_{23}, U_{34}$.
2. **Boundary-clean endpoints:** Setting $a_1 = a_2 = a_3 = a_4 = a$ yields
   $$W^{(3)}_1(a,\dots,a; w) = M_1(M_1(w, a, a), a, a), \qquad W^{(3)}_4(a,\dots,a; w) = M_3(a, a, M_3(a, a, w)).$$
   In $\mathsf{HM}_3$, both simplify to $w$; in $\mathsf{HM}_4$, the right endpoint becomes $\varphi_3^2(a, w)$ while **all interior links still hold verbatim**!
3. **Isolated head $w$:** In $W^{(3)}_1$, the bound variable $w$ occurs **only once** (at the leftmost argument). And looking closely at $W^{(3)}$ itself, it is *already* obtained from the 2-component $n = 2$ witness $W^{(2)} = [M_1(w, a_1, a_2),\; M_2(a_1, a_2, w)]$ by a single uniform doubling step!

---

## 3. The Inductive Doubling Theorem

### Notation

For any operator $M \in U$ and $r \ge 0$, define the left- and right-iterated unary operations:
$$
\begin{aligned}
L_M^0(x, d) &:= x, & L_M^{r+1}(x, d) &:= M\big(L_M^r(x, d),\; d,\; d\big), \\
R_M^0(c, x) &:= x, & R_M^{r+1}(c, x) &:= M\big(c,\; c,\; R_M^r(c, x)\big), \\
\Phi_M^0(c, x) &:= x, & \Phi_M^{r+1}(c, x) &:= M\big(c,\; \Phi_M^r(c, x),\; \Phi_M^r(c, x)\big).
\end{aligned}
$$
Whenever $M_p(u, u, v) = M_{p+1}(u, v, v)$, a one-line induction gives
$$R_{M_p}^r(c, x) = \Phi_{M_{p+1}}^r(c, x) \qquad \text{for all } r \ge 0.$$

Given a sequence of $k = 2^d$ terms $W_1, \dots, W_k$ in variables $(a_1, \dots, a_k; w_1, w)$ (where $w_1$ appears only in $W_1$ and $w$ appears in $W_1, \dots, W_k$), say $W$ is **balanced-valid** if all $k - 1$ links of the complete balanced binary tree on $\{1, \dots, k\}$ hold:
- **Level 0 (unfolding links $U_{2j-1, 2j}$):** For every $1 \le j \le k/2$,
  $$W_{2j-1}(a_1, \dots, a_k;\; a_{2j-1}, a_{2j-1}) = W_{2j}(a_1, \dots, a_k;\; a_{2j}, a_{2j}).$$
- **Level $\ell \ge 1$ (extensionality links $E$):** For every adjacent pair of sibling blocks $B_L, B_R$ of size $2^\ell$, setting all $a_i$ ($i \in B_L$) equal to $c$ and all $a_i$ ($i \in B_R$) equal to $d$ makes the last component of $B_L$ equal to the first component of $B_R$ for **all** $w$.

### Theorem (Inductive Doubling)

> **Theorem (`c_W_ind_spec`, [`theories/Inconsistency_AllN.v`](../theories/Inconsistency_AllN.v)).**
> Let $d \ge 1$ and let $M_1, \dots, M_{d+1}$ satisfy **only** the interior axioms:
> $$M_i(x, x, y) = M_{i+1}(x, y, y) \;\;(1 \le i \le d), \qquad M_i(x, x, x) = x \;\;(1 \le i \le d+1).$$
> Set $k := 2^d$ and $m := 2^{d-1}$. Then there exists an explicit $k$-component system $W^{(d+1)}_1, \dots, W^{(d+1)}_k(a_1, \dots, a_k; w_1, w)$ built solely from $M_1, \dots, M_{d+1}$ such that:
> 1. **Uniform substitution validity (`TreeValidW`):** For every unary map $g$ and binary map $h$ satisfying $h(x, x) = g(x)$, the substituted system $(a_1, \dots, a_k; w) \mapsto W^{(d+1)}\big(g(a_1), \dots, g(a_k);\; h(w, a_1),\; g(w)\big)$ is balanced-valid.
> 2. **Left endpoint:** $W^{(d+1)}_1(a, \dots, a;\; w_1, w) = L_{M_1}^m(w_1, a)$.
> 3. **Right endpoint:** $W^{(d+1)}_k(a, \dots, a;\; w_1, w) = R_{M_{d+1}}^m(a, w)$.

### Proof by Induction on $d \ge 1$

#### Base Case ($d = 1$, $n = 2$, $k = 2$, $m = 1$)
Define
$$W^{(2)}_1(a_1, a_2;\; w_1, w) := M_1(w_1, a_1, a_2), \qquad W^{(2)}_2(a_1, a_2;\; w_1, w) := M_2(a_1, a_2, w).$$
- **Validity (1):** Under $(g, h)$ with $h(x, x) = g(x)$, unfolding $U_{12}$ evaluates
  $$M_1\big(h(a_1, a_1), g(a_1), g(a_2)\big) = M_1\big(g(a_1), g(a_1), g(a_2)\big) = M_2\big(g(a_1), g(a_2), g(a_2)\big),$$
  using only $M_1(x, x, y) = M_2(x, y, y)$.
- **Endpoints (2–3):** $W^{(2)}_1(a, a; w_1, w) = M_1(w_1, a, a) = L_{M_1}^1(w_1, a)$ and $W^{(2)}_2(a, a; w_1, w) = M_2(a, a, w) = R_{M_2}^1(a, w)$.

#### Inductive Step ($d \to d + 1$, so $n = d + 2$, $k \to 2k$, $m \to 2m$)
Assume the theorem holds for $d$ ($k = 2^d$, $m = 2^{d-1}$). Given an interior chain $M_1, \dots, M_{d+2}$, apply the induction hypothesis twice:
- to $(M_1, \dots, M_{d+1})$ to get $W^{\mathrm{prev}}_1, \dots, W^{\mathrm{prev}}_k$, and
- to the $+1$-shifted chain $(M_2, \dots, M_{d+2})$ to get $W^{\mathrm{shift}}_1, \dots, W^{\mathrm{shift}}_k$.

Write the $2k$ variables as $(a_1, \dots, a_k;\; b_1, \dots, b_k)$ and denote the last right-half variable by $d_{\mathrm{end}} := b_k$. Define the endomorphism $\tau(x) := L_{M_2}^m(x, d_{\mathrm{end}})$ and the **head-bridge term** $H_m(w_1, a_1, d_{\mathrm{end}})$ by recursion:
$$H_0(w_1, a_1, d_{\mathrm{end}}) := w_1, \qquad H_{r+1}(w_1, a_1, d_{\mathrm{end}}) := M_1\big(H_r(w_1, a_1, d_{\mathrm{end}}),\; L_{M_2}^r(a_1, d_{\mathrm{end}}),\; d_{\mathrm{end}}\big).$$
Two immediate inductions on $r$ give:
- **Unfolding identity (`c_H_unfold`):** $H_r(a_1, a_1, d_{\mathrm{end}}) = L_{M_2}^r(a_1, d_{\mathrm{end}})$ (using only $M_1(x,x,y) = M_2(x,y,y)$).
- **Diagonal identity (`c_H_diag`):** $H_r(w_1, a, a) = L_{M_1}^r(w_1, a)$ (using only $M_2(a,a,a) = a$).

Now define the $2k$ components of $W^{(d+2)}$:

1. **Left half ($1 \le j \le k$):**
   $$A_j(a_1, \dots, a_k, b_1, \dots, b_k;\; w_1, w) := W^{\mathrm{prev}}_j\big(\tau(a_1), \dots, \tau(a_k);\; H_m(w_1, a_1, d_{\mathrm{end}}),\; \tau(w)\big).$$
2. **Right half ($1 \le j \le k$):**
   Let $S_j := W^{\mathrm{shift}}_j(b_1, \dots, b_k;\; w, w)$. Define the auxiliary $k$-tuple $Y_1, \dots, Y_k$:
   $$Y_1 := L_{M_2}^{m-1}\big(M_2(w, b_1, b_2),\; d_{\mathrm{end}}\big), \qquad Y_2 = \dots = Y_k := L_{M_2}^{m-1}\big(M_3(b_1, b_2, b_2),\; d_{\mathrm{end}}\big).$$
   Notice that $Y$ is balanced-valid: at $U_{12}$ on $(b_1, b_2)$, $M_2(b_1, b_1, b_2) = M_3(b_1, b_2, b_2)$, and $Y_2 = \dots = Y_k$ are identically equal and free of $w$.
   Wrap $S_j$ in $m$ nested layers of $M_{d+2}$:
   $$T^{(0)}_j := S_j, \qquad T^{(r)}_j := M_{d+2}\Big(\tau(a_1),\;\; \Phi_{M_{d+2}}^{r-1}\big(\tau(a_1), Y_j\big),\;\; T^{(r-1)}_j\Big) \quad (1 \le r \le m),$$
   and set $A_{k+j} := T^{(m)}_j$.

#### Verification of All Four Conditions

- **Left-half validity:** For fixed $(b_1, \dots, b_k)$, $d_{\mathrm{end}}$ is constant. Under $(g, h)$ with $h(x,x)=g(x)$, define $g'(x) := L_{M_2}^m(g(x), g(d_{\mathrm{end}}))$ and $h'(w, x) := H_m(h(w, x), g(x), g(d_{\mathrm{end}}))$. Then $h'(x, x) = H_m(g(x), g(x), g(d_{\mathrm{end}})) = g'(x)$ by `c_H_unfold`, so the left half is balanced-valid by IH (1) for $W^{\mathrm{prev}}$.
- **Right-half validity:** For fixed $(a_1, \dots, a_k)$, the three inputs to each wrapper layer are: (i) the constant-across-leaves tree $\tau(a_1)$ (independent of $w$, hence balanced-valid), (ii) the balanced-valid tree $Y$ (note $d_{\mathrm{end}} = b_k$ is identical on both sides of every link in the right half), and (iii) $S = W^{\mathrm{shift}}(b_1,\dots,b_k; w, w)$ (balanced-valid by IH (1) for $W^{\mathrm{shift}}$ with $h(w,x)=g(w)$). Pointwise composition preserves balanced-validity.
- **Center $E$-bridge ($A_k = A_{k+1}$ when $a_1 = \dots = a_k = c$ and $b_1 = \dots = b_k = d_0$, for all $w$):**
  - Left side: Every $\tau(a_j)$ equals $\tau(c)$, so by IH (3) for $W^{\mathrm{prev}}$ and the step identity $M_{d+1}(u, u, v) = M_{d+2}(u, v, v)$,
    $$A_k = W^{\mathrm{prev}}_k\big(\tau(c), \dots, \tau(c);\; \cdot,\; \tau(w)\big) = R_{M_{d+1}}^m\big(\tau(c),\; \tau(w)\big) = \Phi_{M_{d+2}}^m\big(\tau(c),\; \tau(w)\big).$$
  - Right side: On $b_1 = \dots = b_k = d_0$, we have $Y_1 = L_{M_2}^{m-1}(M_2(w, d_0, d_0), d_0) = L_{M_2}^m(w, d_0) = \tau(w)$, and by IH (2) for $W^{\mathrm{shift}}$, $S_1 = L_{M_2}^m(w, d_0) = \tau(w)$ as well! By induction on $r = 0, \dots, m$,
    $$T^{(r)}_1 = \Phi_{M_{d+2}}^r\big(\tau(c),\; \tau(w)\big).$$
    At $r = m$, $A_{k+1} = T^{(m)}_1 = \Phi_{M_{d+2}}^m(\tau(c), \tau(w)) = A_k$!
- **Endpoints ($a_1 = \dots = a_k = b_1 = \dots = b_k = a$):**
  - First component: $\tau(a) = L_{M_2}^m(a, a) = a$ by idempotency of $M_2$, so by IH (2) for $W^{\mathrm{prev}}$ and `c_H_diag`,
    $$A_1 = L_{M_1}^m\big(H_m(w_1, a, a),\; a\big) = L_{M_1}^m\big(L_{M_1}^m(w_1, a),\; a\big) = L_{M_1}^{2m}(w_1, a).$$
  - Last component: $\tau(a) = a$ and $Y_k = L_{M_2}^{m-1}(M_3(a,a,a), a) = a$, so $\Phi_{M_{d+2}}^{r-1}(a, a) = a$ and each layer applies $x \mapsto M_{d+2}(a, a, x)$. Starting from $S_k = R_{M_{d+2}}^m(a, w)$ (by IH (3) for $W^{\mathrm{shift}}$),
    $$A_{2k} = T^{(m)}_k = R_{M_{d+2}}^m\big(a,\; R_{M_{d+2}}^m(a, w)\big) = R_{M_{d+2}}^{2m}(a, w). \qquad \square$$

---

## 4. From Inductive Doubling to RFD and Total Collapse

Let $n \ge 2$, $d = n - 1$, $k = 2^d$, and $m = 2^{d-1}$, and suppose $M_1, \dots, M_n$ satisfy the full order-$n$ HM chain.

1. **Canonical Slot 1:** Define $S^{(1)}_1 := M_1(w, a_1, a_2)$, $S^{(1)}_2 := M_2(a_1, a_2, a_2)$, and $S^{(1)}_j := a_1$ for $3 \le j \le k$. This is balanced-valid (using only $M_1(a_1,a_1,a_2)=M_2(a_1,a_2,a_2)$ at $U_{12}$ and $M_2(a_1,a_1,a_1)=a_1$ at $E_{23}$), with endpoints $S^{(1)}_1(a,\dots,a; w) = M_1(w, a, a) = w$ and $S^{(1)}_k(a,\dots,a; w) = a$.
2. **Residual-Free Diagonal (`hm_all_n_rfd`):** For any $f \in U$, solve the $k$-way mutual fixpoint
   $$A_j = \mu w.\; f\big(S^{(1)}_j(\vec{A}; w),\;\; W^{(n)}_j(\vec{A}; w, w)\big) \qquad (1 \le j \le k).$$
   By balanced-validity of both slots, structural induction on the binary tree merges all $k$ components ($U$-links via `Y_law`, $E$-links via `Y_ext`) to a single element $A := A_1 = \dots = A_k$.
   At the endpoints, the boundary axioms $M_1(x, y, y) = x$ and $M_n(x, x, y) = y$ reduce $L_{M_1}^m(w, A) = w$ and $R_{M_n}^m(A, w) = w$, giving by `Y_ext`:
   $$\mathrm{diag}(f) = \mu w.\, f(w, w) = A_1 = A = A_k = \mu w.\, f(A, w) = \mathrm{rfd}(f, \mathrm{diag}(f)).$$
3. **Total Collapse (`hm_all_n_inconsistent`):**
   - Base link $P(1)$: $\forall a,\; Y(M_1\,a\,a) = a$ (via the nesting lemma $B = \mu x.\mu y.\,M_1 a x y = M_1 a B B = a$).
   - Induction step $P(j) \implies P(j+1)$ for $1 \le j < n$: since $M_j\,a\,a\,z = M_{j+1}\,a\,z\,z$, $P(j)$ says $\mathrm{diag}(M_{j+1}\,a) = a$; applying `hm_all_n_rfd` to $f := M_{j+1}\,a$ immediately yields $a = \mathrm{rfd}(M_{j+1}\,a, a) = Y(M_{j+1}\,a\,a)$.
   - Final step ($j = n$): by $P(n)$ and $M_n\,a\,a\,z = z = I_0\,z$, `Y_ext` gives $Y\,I_0 = Y(M_n\,a\,a) = a$ for every $a \in U$. Hence $\forall x, y \in U,\; x = Y\,I_0 = y$. (For $n = 1$, $P(1)$ already gives $Y\,I_0 = a$ directly without needing RFD.)

> **Bonus Corollary (Connection to Salibra's Diagonal Monoid $\mathbb{D}$):**
> Because $W^{(n)}$ never uses $M_n(x, x, y) = y$ on any interior link, interpreting $W^{(n)}$ inside $\mathsf{HM}_{n+1}$ (one order higher!) immediately proves $\varphi_n^{2^{n-1}} \in \mathbb{D}$ in $T_{n+2}$ — generalizing Salibra's $\varphi_3^2 \in \mathbb{D}$ in $T_5$ to every $n \ge 2$!

---

## 5. Compact 5-Permutability Variant (`theories/Inconsistency_N4.v`)

For the specific case $n = 4$ (5-permutability / $T_5$), the general doubling construction gives an 8-component witness with $m = 4$ wrapper layers (83 DAG nodes). Combining the same doubling idea with our earlier 4-component witness `hm4_phi3_in_D` ($\varphi_3 \in \mathbb{D}$, $m = 1$) in [`theories/HM4_Ladder.v`](../theories/HM4_Ladder.v) yields an even smaller 8-component depth-3 witness ([`theories/Inconsistency_N4.v`](../theories/Inconsistency_N4.v)) with only **1** wrapper layer:

With $\sigma(x) := M_2(x, a_8, a_8)$ and $(R_5, R_6, R_7, R_8) := \mathrm{mirror}(L_4, L_3, L_2, L_1)$ where $L_1, \dots, L_4$ is `hm4_phi3_in_D`:
$$
\begin{aligned}
A_1 &= M_1\big(M_1(w, a_1, a_8),\; \sigma(a_1),\; M_3(\sigma(a_2), \sigma(a_3), \sigma(a_3))\big), \\
A_2 &= M_2\big(M_1(\sigma(a_1), \sigma(a_2), \sigma(w)),\; M_2(\sigma(a_2), \sigma(w), \sigma(a_3)),\; M_3(\sigma(w), \sigma(a_3), \sigma(a_3))\big), \\
A_3 &= M_2\big(M_2(\sigma(a_1), \sigma(w), \sigma(w)),\; M_2(\sigma(a_1), \sigma(w), \sigma(a_3)),\; M_3(\sigma(w), \sigma(a_3), \sigma(a_4))\big), \\
A_4 &= M_3\big(M_2(\sigma(a_1), \sigma(a_3), \sigma(a_3)),\; M_4(\sigma(a_3), \sigma(a_4), \sigma(a_4)),\; M_4(\sigma(a_3), \sigma(a_4), \sigma(w))\big), \\
A_5 &= M_4\big(\sigma(a_1),\; M_2(w, a_5, a_6),\; R_5\big), \\
A_6 &= M_4\big(\sigma(a_1),\; M_3(a_5, a_6, a_6),\; R_6\big), \\
A_7 &= M_4\big(\sigma(a_1),\; a_5,\; R_7\big), \\
A_8 &= M_4\big(\sigma(a_1),\; a_5,\; R_8\big),
\end{aligned}
$$
meeting at the exact center `E45` bridge $M_4(M_2(a_1, a_5, a_5),\; M_2(w, a_5, a_5),\; M_2(w, a_5, a_5))$.

---

## 6. Architecture of the Rocq 9.1.1 Formalization & Reproduction

To formalize the all-$n$ theorem cleanly in [`theories/Inconsistency_AllN.v`](../theories/Inconsistency_AllN.v) without indexing $2^d$ variables by `nat`:
- **Binary-tree mutual fixpoints (`tree_mutual_fixpoint`):** Depth-$d$ tuples of $2^d$ elements of $U$ are encoded directly as complete binary trees of Church pairs (`Pair`, `Fst`, `Snd`), compiled internally in `S, K, I0`. A single `Y` constructs a $2^d$-way mutual fixpoint `IsTreeFix d (B_all @ A) A` for any `d : nat`.
- **Equational validity & collapse (`TreeValid`, `tree_valid_collapse`):** `TreeValid d B` captures the balanced $U$/$E$ equations purely structurally on `Pair @ pL @ pR`, and `tree_valid_collapse` proves $\exists a,\, A = \mathrm{diag\_tup}\; d\; a$ by induction on `d` (`Y_law` at $d=1$, IH + `Y_ext` at $d = S\,d'$).
- **Doubling combinator (`c_W_ind`, `c_W_ind_spec`):** Constructs $W^{(d+1)}$ as a `Fixpoint` returning a `U`-combinator using `c_map2_tree`, `c_zip3_tree`, `c_first_override`, `c_H`, and `c_wrap`, and proves all four invariants simultaneously by induction on `d`.

### Commands to Reproduce & Verify

```bash
# 1. Compile the axiom-free all-n theorem and standalone N=4 witness in Rocq 9.1.1:
rocq compile theories/Inconsistency_AllN.v
rocq compile theories/Inconsistency_N4.v

# 2. Construct and verify the 2^(n-1)-component DAG witnesses in free HM_n
#    (with HM_{n+1} negative controls) for n = 2..10 (~0.25s total):
python3 scripts/mu_search/inductive_bekic.py --check 2 3 4 5 6 7 8 9 10
```
