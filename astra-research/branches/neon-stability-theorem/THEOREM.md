# Sub-Rank Stability of Fast Matrix Multiplication via Walsh-Hadamard Sign-Switched Signed-Gram Operators

## Abstract

We establish a unified theoretical framework and exact rational certification methodology for max-norm forward-error bounds of arbitrary recursive bilinear matrix multiplication algorithms under standard relative floating-point roundoff, using zero added arithmetic operations. Our main results are fourfold:

1. **Unified Switched Signed-Gram Theorem (Theorem 1):** For any bilinear scheme over $\mathbb{R}$ (evaluated by direct signed trees or shared-circuit DAGs) and any finite-state zero-arithmetic controller taking values in the hyperoctahedral-plus-transpose symmetry group $(B_m \times B_n \times B_p) \rtimes \mathbb{Z}_2$, we prove a nonasymptotic all-depth max-norm forward-error bound governed by the joint spectral radius (and exact rational $r$-letter suffix-peeling bounds) of the state-dependent diagonal Signed-Gram trace transfer matrices.
2. **Universal Lower Bound Sandwich (Theorem 2):** Across all zero-arithmetic controllers of arbitrary state count and all grouping depths, every unsigned coefficient-mass analysis is bounded below by the $\ell_1$ average $\overline{\beta}_{\ell_1}(\mathcal{T}) = \frac{1}{mp} \sum_r \|u_r\|_1 \|v_r\|_1 \|w_r\|_1$, while every diagonal Signed-Gram analysis is bounded below by the $\ell_2$ average $\overline{\beta}_{\ell_2}(\mathcal{T}) = \frac{1}{mp} \sum_r \|u_r\|_2 \|v_r\|_2 \|w_r\|_1$.
3. **Global Sign-Consistency Rigidity and Walsh-Hadamard Symmetry Breaking (Theorem 3):** We prove an exact structural obstruction: whenever all left factors align with a single sign vector $s_A$ and all right factors align with a single sign vector $s_B$, stationary Signed-Gram analysis (and even adversarial leaf-multiplication sensitivity) is rigidly locked at the classical base $\beta_{\mathrm{cl}}(\mathcal{T})$ at every recursion depth $L$. We prove that both Winograd (1971) ($\beta_{\mathrm{cl}} = 18$) and Laderman (1976) ($\beta_{\mathrm{cl}} = 35$) suffer from exact global sign-consistency rigidity, and we show how periodic Walsh-Hadamard sign-flipping and transpose switching shatter this obstruction by cancelling child-Gram off-diagonal blocks without adding a single arithmetic operation.
4. **Certified Breakthroughs Across Five Flagship Algorithms (Theorem 4):** Every claimed upper and lower bound is independently certified with zero floating-point reliance by a pure Python standard-library exact verifier (`verify_all.py`). In particular, unmodified 7-product Strassen (1969) achieves a max-norm forward-error base strictly below $7$ (Strassen's own multiplication rank), breaking the rank exponent $\log_2 7 \approx 2.8074$ even including all higher-order rounding terms at IEEE binary16 ($\varepsilon = 2^{-11}$).

---

## 1. Setup and Error Model

Let $\mathcal{T} = \{(c_r, u_r, v_r, w_r)\}_{r=1}^R$ be an exact bilinear scheme for $\langle m, n, p \rangle$ matrix multiplication over $\mathbb{R}$, written in trace convention:
$$
C_{i,k} = (AB)_{i,k} = \sum_{r=1}^R c_r w_r(k, i) \left(\sum_{a,b} u_r(a,b) A_{a,b}\right)\left(\sum_{c,d} v_r(c,d) B_{c,d}\right),
$$
satisfying the $(mn)(np)(pm)$ Brent equations $\sum_{r=1}^R c_r u_r(a,b) v_r(c,d) w_r(e,f) = \delta_{bc}\delta_{de}\delta_{fa}$.

### Floating-Point Model
We use the standard relative roundoff model $\mathrm{fl}(x \circ y) = (x \circ y)(1 + \delta)$ with $|\delta| \le \varepsilon$ for every scalar addition, subtraction, and multiplication, excluding overflow and underflow, with inputs stored exact and scalar products at recursion leaves. Sign changes, index copies, and (for IEEE binary floating point) scaling by exact powers of two $2^{-k}$ incur zero rounding error.

For any fixed local evaluation circuit (either a balanced direct addition tree or a shared-circuit DAG / straight-line program), let $q_U, q_V, q_W$ be the maximum path lengths from input leaves to outputs in the left, right, and output circuits, respectively. If the circuit has **zero cancelling paths** (every source-to-target exact coefficient equals its sum of absolute path masses in magnitude, as holds for direct trees and for Winograd's 15-addition shared DAG), then freezing all rounding parameters of any realized run yields a linear perturbation where every nonzero local coefficient is perturbed relatively by at most $\eta_X = (1 + \varepsilon)^{q_X} - 1$ for $X \in \{U, V, W\}$, and every exact zero remains identically zero. (If accidental cancellations exist in a shared DAG, the 8-mask expansion of `SHARED-CIRCUITS.md` applies with the nonnegative path-mass matrices replacing $|U|, |V|, |W|$ on perturbed masks.)

### Zero-Arithmetic Symmetry Group and Finite-State Controllers
Let $B_d = \{\pm 1\}^d \rtimes S_d$ be the hyperoctahedral group of $d \times d$ signed permutation matrices. For any $(P, Q, R) \in B_m \times B_n \times B_p$, the orthogonal change of variables
$$
U'_r = P^T U_r Q, \qquad V'_r = Q^T V_r R, \qquad W'_r = R^T W_r P
$$
preserves all Brent equations and requires the exact same number of multiplications and additions (only permuting block indices and flipping signs of additions). When $m = p$, transposition $(U'_r, V'_r, W'_r) = (V_r^T, U_r^T, W_r^T)$ is an additional zero-arithmetic symmetry, enlarging the symmetry group to $\mathcal{G}_{m,n,p} = (B_m \times B_n \times B_p) \rtimes \mathbb{Z}_2$ (for $m = p$, else $B_m \times B_n \times B_p$).

A **zero-arithmetic finite-state controller** $\mathcal{A} = (\mathcal{S}, s_0, \mathcal{O}, \delta)$ consists of a finite state set $\mathcal{S}$, an initial state $s_0 \in \mathcal{S}$, a symmetry map $\mathcal{O}: \mathcal{S} \to \mathcal{G}_{m,n,p}$, and a transition map $\delta: \mathcal{S} \times \{1,\dots,R\} \to \mathcal{S}$. At any recursive call in state $s$, the algorithm applies orientation $\mathcal{O}(s)\cdot\mathcal{T}$ and invokes product $r$ recursively in state $\delta(s, r)$. A controller is **$p$-periodic with boundary subset $\mathcal{S}_0 \subseteq \mathcal{S}$** if starting from any $s \in \mathcal{S}_0$, every $p$-step path terminates back in $\mathcal{S}_0$.

---

## 2. Theorem 1: Unified Bilinear Switched Signed-Gram Theorem

Fix a controller $\mathcal{A}$ and a grouping depth $k \ge 1$ such that all $k$-step paths from $\mathcal{S}_0$ terminate in $\mathcal{S}_0$. For each $k$-digit output word $g = (g_1,\dots,g_k) \in [mp]^k$ and pair of boundary states $s, t \in \mathcal{S}_0$, let $\mathcal{P}(g, s, t)$ denote the set of active $k$-level macro rank paths $\pi = (r_1,\dots,r_k)$ starting at $s$, ending at $t$, and having nonzero macro output coefficient $w_{g,\pi} = \prod_{j=1}^k c_{r_j} w^{(s_{j-1})}_{r_j}(g_j) \ne 0$, with macro input vectors $u_\pi = \bigotimes_{j=1}^k u^{(s_{j-1})}_{r_j}$ and $v_\pi = \bigotimes_{j=1}^k v^{(s_{j-1})}_{r_j}$.

Choose arbitrary positive analysis weights $\lambda_\pi > 0$ for each $\pi \in \mathcal{P}(g, s, t)$ (not executed by the algorithm), and form the left and right **Signed Gram matrices**:
$$
H_U(g, s, t) = \sum_{\pi \in \mathcal{P}(g, s, t)} |w_{g,\pi}| \lambda_\pi \, u_\pi u_\pi^T, \qquad
H_V(g, s, t) = \sum_{\pi \in \mathcal{P}(g, s, t)} \frac{|w_{g,\pi}|}{\lambda_\pi} \, v_\pi v_\pi^T.
$$
Let $A_U(g, s, t)$ and $A_V(g, s, t)$ be the nonnegative diagonal matrices of row sums of the corresponding absolute Grams $\sum_\pi |w_{g,\pi}| \lambda_\pi |u_\pi||u_\pi|^T$ and $\sum_\pi (|w_{g,\pi}|/\lambda_\pi) |v_\pi||v_\pi|^T$. Choose nonnegative diagonal majorizers $D_U(g, s, t), D_V(g, s, t)$ and uniform constants $K_U, K_V > 0$ such that for all $g, s, t$:
$$
H_U(g, s, t) \preceq D_U(g, s, t), \qquad A_U(g, s, t) \preceq K_U^2 D_U(g, s, t),
$$
$$
H_V(g, s, t) \preceq D_V(g, s, t), \qquad A_V(g, s, t) \preceq K_V^2 D_V(g, s, t).
$$
Define the nonnegative $|\mathcal{S}_0| \times |\mathcal{S}_0|$ **trace transfer matrices** $M_X(g)$ ($X \in \{U, V\}$) by
$$
M_X(g)[s, t] = \operatorname{tr} D_X(g, s, t).
$$

**Theorem 1 (Nonasymptotic Switched Signed-Gram Forward-Error Bound).**
*Assume that for each $X \in \{U, V\}$, there exist $C_X > 0$ and $\Lambda_X > 0$ such that for every word sequence $g^{(1)}, \dots, g^{(m)} \in [mp]^k$ ($m \ge 1$),*
$$
\mathbf{1}^T M_X(g^{(1)}) M_X(g^{(2)}) \cdots M_X(g^{(m)}) \mathbf{1} \le C_X \Lambda_X^m.
$$
*Set $B = (\Lambda_U \Lambda_V)^{1/(2k)}$, $\eta_U = (1 + \varepsilon)^{k q_U} - 1$, $\eta_V = (1 + \varepsilon)^{k q_V} - 1$, $F_U = (1 + K_U \eta_U)^m$, $F_V = (1 + K_V \eta_V)^m$, and $G = (1 + \varepsilon)^{1 + k m q_W}$. Then for every recursion depth $L = k m$ and all matrices $A, B$ (with zero-cancellation local circuits),*
$$
\|\widehat{C} - AB\|_{\max} \le \sqrt{C_U C_V} \, (G F_U F_V - 1) \, B^L \, \|A\|_{\max} \|B\|_{\max}.
$$

*In particular, any of the following finite rational conditions certifies $\Lambda_X$:*
- *(1-letter column-sum cap): $\Lambda_X = \max_{g, t} \sum_{s \in \mathcal{S}_0} M_X(g)[s, t]$ with $C_X = |\mathcal{S}_0|$.*
- *(Weighted state-norm cap): for positive weights $p \in \mathbb{R}_{>0}^{|\mathcal{S}_0|}$, $\Lambda_X = \max_{g, t} p_t^{-1} \sum_s p_s M_X(g)[s, t]$ with $C_X = \frac{\max_s p_s}{\min_s p_s} |\mathcal{S}_0|$.*
- *($r$-letter suffix peeling, $r \ge 2$): if $\mathbf{1}^T M_X(a) M_X(b_1) \cdots M_X(b_{r-1}) \le \Lambda_X \, \mathbf{1}^T M_X(b_1) \cdots M_X(b_{r-1})$ componentwise for all $r$-tuples $(a, b_1, \dots, b_{r-1})$, then the hypothesis holds with $C_X = |\mathcal{S}_0| \Lambda_X^{-(r-1)} \max_{b_1,\dots,b_{r-1}} \mathbf{1}^T M_X(b_1)\cdots M_X(b_{r-1}) \mathbf{1}$.*

### Proof of Theorem 1
Fix an output entry specified by macro digits $w = g^{(1)} \cdots g^{(m)} \in ([mp]^k)^m$ and freeze all rounding parameters $\delta$ of a realized execution. Define the recursive diagonal suffix weights $J_X(s, \emptyset) = [1]$ and
$$
J_X(s, g w') = \sum_{t \in \mathcal{S}_0} D_X(g, s, t) \otimes J_X(t, w').
$$
Every $J_X(s, w)$ is diagonal with nonnegative entries, and its trace obeys the linear transfer recursion
$$
\operatorname{tr} J_X(s, g w') = \sum_{t \in \mathcal{S}_0} M_X(g)[s, t] \operatorname{tr} J_X(t, w').
$$
Iterating from $\operatorname{tr} J_X(t, \emptyset) = 1$ gives $\operatorname{tr} J_X(s_0, w) \le \mathbf{1}^T M_X(g^{(1)}) \cdots M_X(g^{(m)}) \mathbf{1} \le C_X \Lambda_X^m$. Since every entry of $A$ satisfies $|A_\alpha| \le \|A\|_{\max}$, the weighted Euclidean input norm satisfies $\|J_U(s_0, w)^{1/2} A\|_2 \le \sqrt{\operatorname{tr} J_U(s_0, w)} \|A\|_{\max} \le \sqrt{C_U} \Lambda_U^{m/2} \|A\|_{\max}$, and analogously on the right side.

At macro encoding stage $j \in \{1, \dots, m\}$, equip the encoded prefix rank space with the standard Euclidean norm and the remaining unencoded suffix with $J_X(t, w_{\text{tail}})$, weighting each left macro branch $\pi \in \mathcal{P}(g^{(j)}, s, t)$ by $\sqrt{|w_{g^{(j)},\pi}| \lambda_\pi}$ and each right macro branch by $\sqrt{|w_{g^{(j)},\pi}| / \lambda_\pi}$. Because $D_X(g^{(j)}, s, t) \succeq H_X(g^{(j)}, s, t)$ and $J_X(t, w_{\text{tail}}) \succeq 0$, the exact macro encoder on each fixed prefix and suffix slice is a contraction in the weighted Euclidean norm (summing orthogonal direct sums over terminal states $t$). Because the suffix weight $J_X(t, w_{\text{tail}})$ is diagonal, the realized rounded encoder acts slice-by-slice on each unencoded suffix coordinate even when rounding parameters vary arbitrarily across suffix coordinates and branches. On each slice $x$, every nonzero macro entry is perturbed relatively by at most $\eta_X = (1 + \varepsilon)^{k q_X} - 1$, so by the graph-Laplacian domination $|L|^T |L| \preceq A_X \preceq K_X^2 D_X$,
$$
\|\Delta L_{g^{(j)}, s, t} x\|_2 \le \eta_X \| |L_{g^{(j)}, s, t}| |x| \|_2 \le \eta_X K_X \sqrt{x^T D_X(g^{(j)}, s, t) x}.
$$
Summing over $t$ and across suffix coordinates yields stage operator norm at most $1 + K_X \eta_X$ and deviation from the exact stage encoder at most $K_X \eta_X$. Telescoping across $m$ stages bounds the realized full encoder norm by $F_X = (1 + K_X \eta_X)^m$ and its deviation from the exact encoder by $F_X - 1$.

At the leaves, every complete path reaches the fixed output through a unique output summation chain of length at most $k m q_W$ additions plus one leaf multiplication; thus the diagonal pairing between weighted left and right leaf vectors has exact entries of modulus $1$ and realized entries perturbed relatively by at most $G - 1$ where $G = (1 + \varepsilon)^{1 + k m q_W}$. Writing $\widehat{C}_w - C_w = \widehat{E}_U^T \widehat{P} \widehat{E}_V - E_U^T P E_V$ and telescoping the three factors yields
$$
|\widehat{C}_w - C_w| \le (G F_U F_V - 1) \|J_U(s_0, w)^{1/2} A\|_2 \|J_V(s_0, w)^{1/2} B\|_2 \le \sqrt{C_U C_V}(G F_U F_V - 1) B^L \|A\|_{\max} \|B\|_{\max}.
$$
For $L = km + r$ with $0 < r < k$, padding the proof (not the algorithm) with $r$ remainder levels via absolute diagonal Grams alters only the constant prefactor while preserving the exact exponential base $B$. $\square$

---

## 3. Theorem 2: Universal Lower Bound Sandwich

For any bilinear scheme $\mathcal{T} = \{(c_r, u_r, v_r, w_r)\}_{r=1}^R$ for $\langle m, n, p \rangle$, define the $\ell_1$ and $\ell_2$ normalized masses:
$$
\overline{\beta}_{\ell_1}(\mathcal{T}) = \frac{1}{mp} \sum_{r=1}^R |c_r| \|u_r\|_1 \|v_r\|_1 \|w_r\|_1, \qquad
\overline{\beta}_{\ell_2}(\mathcal{T}) = \frac{1}{mp} \sum_{r=1}^R |c_r| \|u_r\|_2 \|v_r\|_2 \|w_r\|_1.
$$

**Theorem 2 (Universal Lower Bounds Over All Zero-Arithmetic Controllers).**
*Let $\mathcal{A}$ be ANY zero-arithmetic controller for $\mathcal{T}$ (arbitrary finite or infinite state space, arbitrary transition policy over $\mathcal{G}_{m,n,p}$, arbitrary recursion depth $L \ge 1$). Then:*
1. *(Universal Unsigned Barrier): The worst-case depth-$L$ unsigned coefficient mass satisfies $\max_{w \in [mp]^L} \sum_{\pi} |w_{w,\pi}| \|u_\pi\|_1 \|v_\pi\|_1 \ge \overline{\beta}_{\ell_1}(\mathcal{T})^L$.*
2. *(Universal Signed-Gram Floor): For ANY diagonal Signed-Gram majorizers $J_U(s_0, w) \succeq H_U(s_0, w)$ and $J_V(s_0, w) \succeq H_V(s_0, w)$ with ANY positive per-path weights $\lambda_\pi > 0$ (and any grouping depth $k$, state partition, or JSR norm),*
$$
\max_{w \in [mp]^L} \sqrt{\operatorname{tr} J_U(s_0, w) \operatorname{tr} J_V(s_0, w)} \ge \overline{\beta}_{\ell_2}(\mathcal{T})^L.
$$

### Proof of Theorem 2
Every element of $\mathcal{G}_{m,n,p}$ is a signed permutation (and optional transpose), which preserves both $\|u_r\|_1 \|v_r\|_1 \|w_r\|_1$ and $\|u_r\|_2 \|v_r\|_2 \|w_r\|_1$. For any fixed depth-$L$ output word $w$, positive semidefiniteness $J_X(s_0, w) \succeq H_X(s_0, w)$ implies $\operatorname{tr} J_X(s_0, w) \ge \operatorname{tr} H_X(s_0, w)$. By Cauchy-Schwarz,
$$
\sqrt{\operatorname{tr} J_U(s_0, w) \operatorname{tr} J_V(s_0, w)} \ge \sqrt{\left(\sum_\pi |w_{w,\pi}| \lambda_\pi \|u_\pi\|_2^2\right)\left(\sum_\pi \frac{|w_{w,\pi}|}{\lambda_\pi} \|v_\pi\|_2^2\right)} \ge \sum_\pi |w_{w,\pi}| \|u_\pi\|_2 \|v_\pi\|_2.
$$
Summing over all $(mp)^L$ output words $w$ factors inductively level-by-level because both the $\ell_2$ norm and $|w_{w,\pi}|$ are multiplicative across Kronecker products and invariant under $\mathcal{G}_{m,n,p}$:
$$
\sum_{w \in [mp]^L} \sqrt{\operatorname{tr} J_U(s_0, w) \operatorname{tr} J_V(s_0, w)} \ge \left(\sum_{r=1}^R |c_r| \|u_r\|_2 \|v_r\|_2 \|w_r\|_1\right)^L = (mp \cdot \overline{\beta}_{\ell_2}(\mathcal{T}))^L.
$$
By averaging over the $(mp)^L$ output words, the maximum is at least $\overline{\beta}_{\ell_2}(\mathcal{T})^L$. Replacing $\ell_2$ by $\ell_1$ proves part (1) in one line. $\square$

---

## 4. Theorem 3: Global Sign-Consistency Rigidity and Walsh-Hadamard Symmetry Breaking

**Definition.** A bilinear scheme $\mathcal{T}$ is **globally sign-consistent** if there exist sign vectors $s_A \in \{\pm 1\}^{mn}$ and $s_B \in \{\pm 1\}^{np}$ such that for every $r \in \{1,\dots,R\}$, the entries of $u_r \odot s_A$ all have the same sign (weakly) and the entries of $v_r \odot s_B$ all have the same sign (weakly).

**Theorem 3A (Global Sign-Consistency Rigidity).**
*If $\mathcal{T}$ is globally sign-consistent, then for stationary evaluation at EVERY depth $L \ge 1$:*
1. *Every depth-$L$ Signed-Gram majorizer obeys $\max_w \sqrt{\operatorname{tr} J_U(w) \operatorname{tr} J_V(w)} \ge \beta_{\mathrm{cl}}(\mathcal{T})^L$, where $\beta_{\mathrm{cl}}(\mathcal{T}) = \max_g \sum_r |c_r w_r(g)| \|u_r\|_1 \|v_r\|_1$ is the classical Ballard bound. Thus stationary Signed-Gram achieves zero asymptotic improvement at any depth $L$.*
2. *Even in the restricted adversarial leaf-multiplication perturbation model (with exact input and output sums), the rank-1 Kronecker sign inputs $A_L = s_A^{\otimes L}$, $B_L = s_B^{\otimes L}$ simultaneously maximize $|u_\pi^T A_L| = \|u_\pi\|_1$ and $|v_\pi^T B_L| = \|v_\pi\|_1$ on every single path $\pi$, giving exact sensitivity $\beta_{\mathrm{cl}}(\mathcal{T})^L$.*

**Proof.** On the maximizing output digit $g^*$ achieving $\beta_{\mathrm{cl}}(\mathcal{T})$, let $w^* = (g^*,\dots,g^*)$. Under the diagonal sign conjugation $S_A = \operatorname{diag}(s_A)^{\otimes L}$, every entry of $S_A H_U(w^*) S_A$ is nonnegative, so $s_A^{\otimes L}$ achieves $(s_A^{\otimes L})^T H_U(w^*) s_A^{\otimes L} = \sum_\pi |w_{w^*,\pi}| \lambda_\pi \|u_\pi\|_1^2$. Since $J_U(w^*) \succeq H_U(w^*)$ is diagonal and $(s_A^{\otimes L})_i^2 = 1$, we have $\operatorname{tr} J_U(w^*) = (s_A^{\otimes L})^T J_U(w^*) s_A^{\otimes L} \ge \sum_\pi |w_{w^*,\pi}| \lambda_\pi \|u_\pi\|_1^2$, and similarly for $V$. Cauchy-Schwarz gives $\sqrt{\operatorname{tr} J_U(w^*) \operatorname{tr} J_V(w^*)} \ge \sum_\pi |w_{w^*,\pi}| \|u_\pi\|_1 \|v_\pi\|_1 = \beta_{\mathrm{cl}}(\mathcal{T})^L$. $\square$

**Corollary (Exact Rigidity of Winograd 1971 and Laderman 1976).**
- **Winograd (1971)** ($\langle 2,2,2\rangle:7$, 15 additions) is globally sign-consistent with $s_A = (+1,+1,-1,-1)$ and $s_B = (+1,-1,-1,+1)$; stationary Winograd is rigidly locked at $\beta_{\mathrm{cl}} = 18$ at all depths.
- **Laderman (1976)** ($\langle 3,3,3\rangle:23$) is globally sign-consistent with $s_A = (+1,+1,+1,-1,-1,-1,-1,-1,-1)$ and $s_B = (+1,-1,-1,-1,+1,+1,+1,-1,-1)$; stationary Laderman is rigidly locked at the super-cubic base $\beta_{\mathrm{cl}} = 35 > 27$ at all depths.

**Theorem 3B (Walsh-Hadamard Child-Gram Cancellation).**
*In a $2$-level macro block where level-$1$ branches $r \in \mathcal{R}$ call child orientations conjugated by diagonal sign matrices $D_{1,r} \in \{\pm 1\}^m$, $D_{2,r} \in \{\pm 1\}^n$, $D_{3,r} \in \{\pm 1\}^p$ (zero added arithmetic) and merge into the same terminal state $t$, the $(a, a)$ diagonal block of the $2$-level left Signed Gram takes the form*
$$
(H_U)_{a,a} = \sum_{r \in \mathcal{R}} \alpha_{r,a} \, S_{U,r} H_{U,\mathrm{child}} S_{U,r}, \qquad S_{U,r} = D_{1,r} \otimes D_{2,r}.
$$
*Because the character group $\{D_1 \otimes D_2 : D_1 \in \{\pm 1\}^m, D_2 \in \{\pm 1\}^n\}$ satisfies $\mathbb{E}[(S_U)_{p} (S_U)_{q}] = \delta_{p,q}$ for all $p, q \in [mn]$, assigning complementary Walsh sign patterns across sibling branches cancels off-diagonal entries of $H_{U,\mathrm{child}}$ (and symmetrically $H_{V,\mathrm{child}}$), driving the child Gram toward $\operatorname{diag}(H_{\mathrm{child}})$ whose trace achieves the $\ell_2$ floor of Theorem 2. Crucially, merging the sign state back to a small boundary set $\mathcal{S}_0$ every $p$ levels ($p$-periodic sign-XOR controllers) ensures that opposite-sign sibling branches accumulate in the SAME terminal-state Gram block $H_X(g, s, t)$ rather than being split across separate states.*

---

## 5. Exact Convex SDP Dual Lower Bounds

For any fixed controller $\mathcal{A}$ and group depth $k$, fix an output word $g$ and boundary terminal state $t \in \mathcal{S}_0$. Suppose for each start state $s \in \mathcal{S}_0$ we specify integer dual correlation vectors $X_i^{(s)} \in \mathbb{Z}^{n_U}$ and $Y_j^{(s)} \in \mathbb{Z}^{n_V}$ satisfying $\|X_i^{(s)}\|_2^2 \le D^2$ and $\|Y_j^{(s)}\|_2^2 \le D^2$ for an integer denominator $D > 0$. Then $G_X^{(s)} = D^{-2} X^{(s)} (X^{(s)})^T \succeq 0$ has diagonal entries $\le 1$, so for ANY diagonal majorizer $D_U(g, s, t) \succeq H_U(g, s, t)$ and ANY positive path weights $\lambda_\pi > 0$:
$$
\operatorname{tr} D_U(g, s, t) \ge \operatorname{tr}(D_U G_X^{(s)}) \ge \operatorname{tr}(H_U G_X^{(s)}) = \frac{1}{D^2} \sum_{\pi \in \mathcal{P}(g,s,t)} |w_{g,\pi}| \lambda_\pi \left\|\sum_i u_{\pi, i} X_i^{(s)}\right\|_2^2,
$$
and similarly for $D_V$ with $1/\lambda_\pi$. Summing over $s \in \mathcal{S}_0$ and applying Cauchy-Schwarz eliminates all path weights $\lambda_\pi$:
$$
\sqrt{\left(\sum_s \operatorname{tr} D_U(g, s, t)\right)\left(\sum_s \operatorname{tr} D_V(g, s, t)\right)} \ge \frac{1}{D^2} \sum_{s \in \mathcal{S}_0} \sum_{\pi \in \mathcal{P}(g,s,t)} |w_{g,\pi}| \left\lfloor \left\|\sum_i u_{\pi,i} X_i^{(s)}\right\|_2 \left\|\sum_j v_{\pi,j} Y_j^{(s)}\right\|_2 \right\rfloor.
$$
The right-hand side is computed purely with exact integers and `math.isqrt`, yielding a zero-float lower bound valid over ALL possible choices of positive path weights $\lambda_\pi$ and diagonal majorizers for the fixed controller and single-word column-sum norm.

---

## 6. Certified Results Across Five Flagship Algorithms

All upper and lower bounds below are independently certified with zero floating-point reliance by the standalone pure-Python-stdlib verifier `verify_all.py`, and end-to-end exact recursive execution with zero added arithmetic is checked by `verify_execution_exact.py`.

### 6.1 Strassen (1969) $\langle 2,2,2\rangle:7$ (Zero Added Operations)

Universal lower bounds (Theorem 2): $\overline{\beta}_{\ell_1} = 8$ (cubic barrier, $\log_2 8 = 3.0000$), $\overline{\beta}_{\ell_2} = 2 + 2\sqrt{2} \approx 4.828427$.
Prior benchmarks: textbook stationary $12$ ($\log_2 = 3.5850$); stationary Signed-Gram $4 + 4\sqrt{2} < 9.656855$; 2-state column-swap Signed-Gram `< 7.463644` at $k=5$ (with $k=4$ dual `> 7.437360`, Flywheel node `aebb0ecd`).

Our **8-orientation complement-mask controller** uses only the 8 orientations $(0, a, a, s_1, 0, s_3, a)$ for $a \in \{0,1\}$ (transpose + column/inner swap) and $(s_1, s_3) \in \{0,1\}^2$ (row sign on $A,C$ and column sign on $B,C$, keeping $s_2 = 0$ to preserve transpose anti-correlation). Transitions flip parity via masks $(13, 19)$ and flip $(s_1, s_3)$ via complementary $P_0$-symmetric masks $(108, 19)$ from parity $0$ and $(13, 114)$ from parity $1$, resetting $(s_1, s_3) \to (0,0)$ every $p$ levels so all sign-flipped sibling branches merge into the two boundary states $\{0, 1\}$.

| Strassen Controller (0 added ops) | Group $k$ | States | Exact $\Lambda_U, \Lambda_V$ | Certified Upper Base $B$ | Exponent $\log_2 B$ | Exact Dual Lower Base | Binary16 ($\varepsilon=2^{-11}$) Effective Base |
|---|---:|---:|---|---:|---:|---:|---:|
| Pure 2-state transpose `(13, 19) + col+in+T` | 4 | 2 | `264642303/100000`, `264642317/100000` | `< 7.172406` | `2.84246` | `> 7.120633` | `< 7.194075` |
| 8-orient `(108, 19, 13, 114)` $p=3$ | 3 | 18 | `15375281/50000`, `30750517/100000` | **`< 6.749697`** | **`2.75482`** | `> 6.721818` | **`< 6.767996 < 7`** |
| 8-orient `(108, 19, 13, 114)` $p=4$ | 4 | 26 | `23960817/12500`, `95843643/50000` | **`< 6.616802`** | **`2.72613`** | `> 6.579989` | **`< 6.638588 < 7`** |
| 8-orient `(108, 19, 13, 114)` $p=5$ (unbal) | 5 | 34 | `316312769/25000`, `1265253349/100000` | **`< 6.613562`** | **`2.72543`** | n/a | **`< 6.638124 < 7`** |
| 8-orient `(108, 19, 13, 114)` $p=5$ (bal) | 5 | 34 | `602832679/50000`, `30141649/2500` | **`< 6.550062`** | **`2.71151`** | `> 6.477254` | **`< 6.574650 < 7`** |

Every $p \ge 3$ certificate breaks Strassen's own rank barrier $7$ ($\log_2 7 \approx 2.807355$), including all higher-order rounding terms at IEEE binary16 ($\varepsilon = 2^{-11}$). The $p=3$ and $p=4$ exact dual lower bounds sit within $0.41\%$ and $0.56\%$ of our primal upper bounds, respectively.

### 6.2 Winograd (1971) $\langle 2,2,2\rangle:7$ (Actual 15-Addition Shared-Circuit SLP)

- **Rigidity (Theorem 3A):** Globally sign-consistent with $s_A = (+1,+1,-1,-1)$, $s_B = (+1,-1,-1,+1)$. Stationary base is rigidly locked at $18$ at all depths.
- **Universal barriers (Theorem 2):** $\overline{\beta}_{\ell_1} = 14$, $\overline{\beta}_{\ell_2} = 6.5$.
- **Zero-cancellation 15-addition DAG:** Verified identically that Winograd's $4 + 4 + 7 = 15$ addition DAG has path depths $(q_U, q_V, q_W) = (3, 3, 3)$ and zero cancelling paths on all three sides; thus Theorem 1 applies directly to the actual 15-addition implementation without extra DAG masks.
- **Certified 3-periodic 4-state Walsh-switched bound (`winograd_15add_p3`):** Klein-4 rotation of the light $C_{00}$ output plus 3-periodic Walsh sign-flipping yields single-word column-sum base **`< 12.997227`** ($\Lambda_U = 219560317/100000$, $\Lambda_V = 6861203/3125$) and exact 2-step suffix-peeling JSR base **`< 12.940834`** ($\log_2 = 3.69386$), strictly shattering both the stationary rigid floor $18$ and the universal unsigned switched barrier $14$. (Can Winograd 15-add break the cubic barrier $8$? Not at $k=3$; its universal $\ell_2$ floor is $6.5 < 8$, leaving the asymptotic Signed-Gram infimum between $6.5$ and $12.94$ open.)

### 6.3 Laderman (1976) $\langle 3,3,3\rangle:23$ (Pure Ternary, Cubic Barrier 27)

- **Rigidity (Theorem 3A):** Globally sign-consistent with $s_A = (+,+,+,-,-,-,-,-,-)$, $s_B = (+,-,-,-,+,+,+,-,-)$. Stationary Laderman is rigidly locked at the super-cubic base $35$ ($\log_3 35 = 3.2362 > 3$) at all depths.
- **3-State $\mathbb{Z}_3$ Column-Cyclic Exact Balance:** Shifting columns of $B, C$ by $s \in \mathbb{Z}_3$ sums every single one of the 9 output masses to exactly $73$, matching the universal unsigned switched floor $\overline{\beta}_{\ell_1} = 73/3 \approx 24.3333 < 27$ ($\overline{\beta}_{\ell_2} \approx 10.8426$). Already at 1 level unsigned, 3-state switching breaks the cubic barrier $27$ with column cap $25$.
- **Certified 3-state 2-periodic Walsh+transpose bound (`laderman_3state_p2`):** Across all 81 output words (27 $\mathbb{Z}_3$-reduced words + exact shift equivariance), we certify single-word column-sum base **`< 23.959777`** and exact 2-step suffix-peeling JSR base **`< 23.815503`** ($\log_3 = 2.8856 < 3$), strictly breaking the cubic barrier $27$, the universal unsigned switched barrier $73/3 = 24.3333$, and $24$, approaching Laderman's rank $23$.

### 6.4 AlphaEvolve / Dumas-Pernet-Sedoglavic (2025) $\langle 4,4,4\rangle:48$ over $\mathbb{Q}$ (Cubic Barrier 64)

DPS 48 has dyadic denominators dividing $8$ (exact bit shifts in IEEE binary floating point, incurring zero rounding error for scaling).
- **Baselines:** Classical stationary base is $288$ ($\log_4 288 = 4.0850$); universal unsigned switched barrier is $\overline{\beta}_{\ell_1} = 256$ ($\log_4 256 = 4.0000$, so no unsigned switching can break $n^4$); universal Signed-Gram floor is $\overline{\beta}_{\ell_2} \approx 34.8160 < 64$.
- **1-Level Stationary Signed-Gram (`dps48_stationary_1lvl`):** Exact Bareiss certification over all 16 outputs gives base **`< 110.729290`** ($\log_4 = 3.3955$, $\max \operatorname{tr} D_U \operatorname{tr} D_V = 122609756638641/10^{10}$), with exact integer dual lower bound `> 104.109470`. With zero switching and zero extra arithmetic, this slashes classical $288$ by $2.60\times$ and beats textbook Strassen$^2$ ($144$).
- **2-Periodic Walsh Sign-Flipped DPS 48 (`dps48_walsh_2per`):** Using 48 branch-specific Walsh sign flips returning to a single boundary state (zero added arithmetic), exact integer certification over all $16 \times 16 = 256$ output words (512 matrices of dimension $256 \times 256$) certifies base **`< 87.006381`** ($\log_4 = 3.2215$, avg `81.34`, min `76.96`, exact 4th power `716332115452639/12500000`). This is $3.31\times$ below classical $288$, $2.94\times$ below the universal unsigned switched barrier $256$, and strictly beats stationary Signed-Gram Strassen$^2$ ($(4+4\sqrt{2})^2 \approx 93.255$). Note: DPS 48 does not yet break the cubic barrier $64$ at $k=2$, though its $\ell_2$ floor $34.82 < 64$ leaves deeper/multi-level Walsh switching open.

### 6.5 Neon $\langle 7,7,7\rangle:248$ Pure Ternary vs Ultra1 $\langle 7,7,7\rangle:246$ over $\mathbb{Q}$ (Cubic Barrier 343)

Both 7x7x7 tensors pass all 117,649 exact Brent equations.
- **Neon $\langle 7,7,7\rangle:248$ ($\mathbb{Z}_T$):** Classical base $2125$ ($\overline{\beta}_{\ell_1} = 7029/7 \approx 1004.1429$, $\overline{\beta}_{\ell_2} \approx 141.61$). Certified 1-level stationary Signed-Gram base **`< 1635.3190`**. Certified 49-state $\mathbb{Z}_7 \times \mathbb{Z}_7$ (12-target clustered) 3-letter suffix-peeling Signed-Gram base **`< 998.356748`**, strictly breaking the universal unsigned switched barrier $7029/7 \approx 1004.1429$ and cutting classical $2125$ by $2.13\times$.
- **Ultra1 $\langle 7,7,7\rangle:246$ ($\mathbb{Q}$):** Classical base $10415.5$ ($\overline{\beta}_{\ell_1} = 923017/392 \approx 2354.6352$). Certified 1-level stationary Signed-Gram base **`< 7222.4326`**. Pure ternary 248 thus enjoys a $4.42\times$ stationary Signed-Gram stability advantage (and $2.34\times$ universal unsigned switched advantage) over rational 246 at the cost of only 2 extra multiplications.

---

## 7. Scope and Limitations

- All results are deterministic worst-case max-norm forward-error upper bounds under standard relative floating-point roundoff excluding overflow/underflow, with scalar leaf products. They are not rank reductions, runtime claims, or claims that observed IEEE errors attain the bounds.
- Exact dual lower bounds certify tightness of the separate diagonal Signed-Gram framework for a fixed controller, group depth $k$, and single-word column-sum norm; they are not lower bounds on true IEEE roundoff or on richer controllers / deeper groups.
- For DPS 48, exactness of dyadic divisions by $2, 4, 8$ holds in binary floating point (IEEE 754) outside subnormal/underflow ranges; in a non-binary base, scaling adds at most 1 rounding depth per level.

