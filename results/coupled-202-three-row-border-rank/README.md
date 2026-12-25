# Beyond Weak Border Apolarity: Sharp Coupled $(201)+(102)+(202)$ Lower Bounds and Exact Small-Format World Records for $M_{\langle 3, v, w \rangle}$

## Abstract and Summary of Results

We prove two new complex border rank lower bounds for matrix multiplication tensors $M_{\langle 3, v, w \rangle}$ by coupling weak border apolarity ($(201)$ and $(102)$ prolongations) with Mańdziuk's $(202)$ square test for the topological $\mathrm{Slip}$ condition (`arXiv:2609.12121`, Proposition 8.2 / Lemma 5.5, extending Mańdziuk's Remark 7.1 for $M_{\langle 3, 3, 3 \rangle}$ at $r = 16$). Combining a $T_V \times T_W$-equivariant $2 \times 2$ block decomposition of $f^{\wedge\wedge}_{F_{101}}$, exact $\mathbb{Q}$-verified $6$-pair subadditivity across all $3{,}850$ discrete decreasing $2 \times 2$ $\mathfrak{sl}_3$-grids, exact $\mathbb{Z}[t]$ polynomial verification and inclusion monotonicity for the continuous $\mathbb{P}^1$-family $4_{\mathrm{gen}}$, a directional weighted Young diagram inequality, and a three-triangle joint-convexity reduction certified by $124$ exact rational bivariate Bernstein polynomials, we obtain:

1. **Theorem 1 (Closed-Form Sharp Coupled Bound for $M_{\langle 3, v, w \rangle}$ and $M_{\langle 3, n, n \rangle}$).**
   Let $c^* = 2.327649895377\dots$ be the unique root in $(2, 3)$ of the quartic
   $$974169\, c^4 + 11275488\, c^3 - 30396672\, c^2 - 9830400\, c + 16777216 = 0.$$
   For **every** pair of integers $(v, w)$ satisfying $2 \le v \le w \le \frac{63}{50} v = 1.26\, v$,
   $$\underline{R}_{\mathbb{C}}(M_{\langle 3, v, w \rangle}) \;\ge\; \left\lceil v w + \left(c^* - \frac{3}{4}\right) v + \frac{3}{4} w - \frac{5}{2}\sqrt{v} \right\rceil.$$
     - **Square slices ($v = w = n \ge 2$):** Reduces directly to
     $$\underline{R}_{\mathbb{C}}(M_{\langle 3, n, n \rangle}) \;\ge\; \left\lceil n^2 + c^*\, n - \frac{5}{2}\sqrt{n} \right\rceil \;\approx\; n^2 + 2.327650\, n - 2.5\sqrt{n}.$$
     This beats both Landsberg-Ottaviani (2015, $n^2 + 2 n$) and Conner-Harper-Landsberg (2023, *Forum of Mathematics, Pi* 11, e17, `arXiv:1911.07981`, Theorem 1.6: $n^2 + 2 n + 1$ for $n \ge 21$ and asymptotically $n^2 + (\frac{16\sqrt{78} - 96}{21} - \varepsilon) n + 1 \approx n^2 + 2.157532\, n$ via weak border apolarity), more than doubling the asymptotic linear gain above $n^2 + 2 n$ from $+0.157532\, n$ to $+0.327650\, n$ (a net jump of $+0.170118\, n$ over CHL's best asymptotic constant). The closed-form formula strictly exceeds $n^2 + 2 n + 1$ for **all $n \ge 65$** (versus $n \ge 265$ under weak border apolarity), and direct evaluation of the exact finite-$n$ coupled bound already beats $n^2 + 2 n + 1$ at **$n = 59$** ($\underline{R}_{\mathbb{C}}(M_{\langle 3, 59, 59 \rangle}) \ge 3601 > 3600$).
   - **Asymptotic sharpness:** Explicit asymmetric full-$\mathfrak{sl}_3$ hook witnesses (arm $a \approx 0.18090\, n$, leg $b \approx 0.11006\, n$) satisfy all three constraints $(201)$, $(102)$, and partial $(202)$ with $d / n \to c^* = 2.327649895\dots$, proving that $c^*$ is the exact asymptotic limit of coupled $(201)+(102)+(202)$ border apolarity on $M_{\langle 3, n, n \rangle}$.
   - **Widened rectangular cone ($1 \le w / v \le 1.26$, asymptotically $w / v < 1.262186\dots$):** Beats Landsberg-Ottaviani $(v + 2) w = v w + 2 w$ by a linear term $+\Omega(v)$ across more than double the cone width of weak border apolarity ($1 \le w / v < 9 / 8 = 1.125$).

2. **Theorem 2 (Exact Small-Format World Records for $M_{\langle 3, v, w \rangle}$).**
   Exhaustive $B_G$-fixed $F_{101}$ enumeration under $(201)+(102)+(202)$, handling the continuous $\mathbb{P}^1$-family $4_{\mathrm{gen}}$ rigorously via exact $\mathbb{Z}[t]$ block constants on $1$- and $2$-cell blocks and pure inclusion monotonicity $M_t \subset 5_b$ on $3$- and $4$-cell blocks, proves the following exact complex border rank lower bounds (recovering $M_{\langle 3, 3, 3 \rangle} \ge 17$ from Conner-Harper-Landsberg 2023 and Mańdziuk 2026 Remark 7.1, and establishing eight new small-format records that beat Landsberg-Ottaviani and, on every square slice $n \in \{4, 5, 6, 7, 8\}$, strictly exceed $n^2 + 2 n + 1$):
   $$\underline{R}_{\mathbb{C}}(M_{\langle 3, 4, 4 \rangle}) \ge 26, \quad \underline{R}_{\mathbb{C}}(M_{\langle 3, 4, 5 \rangle}) \ge 31, \quad \underline{R}_{\mathbb{C}}(M_{\langle 3, 5, 5 \rangle}) \ge 37, \quad \underline{R}_{\mathbb{C}}(M_{\langle 3, 5, 6 \rangle}) \ge 43,$$
   $$\underline{R}_{\mathbb{C}}(M_{\langle 3, 6, 6 \rangle}) \ge 50, \quad \underline{R}_{\mathbb{C}}(M_{\langle 3, 6, 7 \rangle}) \ge 57, \quad \underline{R}_{\mathbb{C}}(M_{\langle 3, 7, 7 \rangle}) \ge 65, \quad \underline{R}_{\mathbb{C}}(M_{\langle 3, 8, 8 \rangle}) \ge 83.$$

3. **Section 4 (Honest Barrier Diagnostics).**
   We document verified obstructions on companion targets:
   - $M_{\langle 3, 3, 3 \rangle}$ at $r = 17$: all $29$ triples passing partial $(220)/(202)/(022) \ge 289$ also pass partial $(211)/(121)/(112) \ge 425$, $(320)/(230) \ge 289$, $(221) \ge 425$, and admit split $B_G$-fixed $F_{020}$ extensions passing $(030) \ge 17$, $(040) \ge 153$, and $(130) \ge 289$; similarly, $M_{\langle 2, 3, 4 \rangle}$ at $r = 17$ survives partial $(211) \ge 408$ across all sampled pairs (codimension $494$ to $525$).
   - Doležálek-Michałek (`arXiv:2602.12762`) higher tangency flattenings $\Phi_{T, p}^A(M_{\langle 3, 3, 3 \rangle})$ factor as $\mathrm{Id}_{W^*} \otimes \mathrm{Id}_W \otimes \Psi_{T, p}(3)$ and have exact $\mathbb{Q}$-ranks $729, 2916, 5994, 5994$ for $p = 1, 2, 3, 4$, capping at $\underline{R}_{\mathbb{C}}(M_{\langle 3, 3, 3 \rangle}) \ge 14$.
   - For $M_{\langle 4, n, n \rangle}$, the symmetric full-$\mathfrak{sl}_4$ hook passes partial $(202)$ at $d / n \to \frac{15(\sqrt{2513} - 31)}{97} \approx 2.95822 < 3$, so partial $(202)$ alone cannot beat Landsberg-Ottaviani $n^2 + 3 n$ for $m = 4$.

Every linear-algebraic rank, poset check, $\mathbb{Z}[t]$ polynomial elimination, rational bivariate Bernstein polynomial, small-format enumeration, hook sharpness witness, and barrier computation is verified with **zero floating-point arithmetic** in [`verify.py`](verify.py) (standalone Python 3 standard library, deterministic JSON receipt in `verified.json`, exit code $0$).

---

## 1. Preliminaries: Border Apolarity, the $(202)$ Square Test, and Block Decomposition

### 1.1 Borel Reduction and the $\mathfrak{sl}_3$ Submodule Poset

Let $U \cong \mathbb{C}^3$, $V \cong \mathbb{C}^v$, $W \cong \mathbb{C}^w$ ($v, w \ge 2$), and set
$$A = U^* \otimes V \cong \mathbb{C}^{3v}, \qquad B = V^* \otimes W \cong \mathbb{C}^{vw}, \qquad C = W^* \otimes U \cong \mathbb{C}^{3w},$$
with $X = \mathbb{P}A \times \mathbb{P}B \times \mathbb{P}C = \mathbb{P}^{3v-1} \times \mathbb{P}^{vw-1} \times \mathbb{P}^{3w-1}$ and Cox ring $S[X] = \mathrm{Sym}(A^*) \otimes \mathrm{Sym}(B^*) \otimes \mathrm{Sym}(C^*)$. The matrix multiplication tensor $T = M_{\langle 3, v, w \rangle} \in A \otimes B \otimes C$ is invariant under $G = \mathrm{GL}(U) \times \mathrm{GL}(V) \times \mathrm{GL}(W)$. Fix standard bases $\{u_0, u_1, u_2\}$ of $U$, $\{v_0, \dots, v_{v-1}\}$ of $V$, and $\{w_0, \dots, w_{w-1}\}$ of $W$, with dual bases $\{u^i\}, \{v^j\}, \{w^q\}$. Let $B_G = B_U \times B_V \times B_W \subset G$ be the Borel subgroup of upper-triangular matrices on $U$ and $V$ and lower-triangular matrices on $W$ (upper-triangular on $W^*$ in the reversed basis), with maximal torus $T_G = T_U \times T_V \times T_W$.

By the Border Apolarity Theorem with Borel symmetry reduction (Buczyńska-Buczyński 2021, *Duke Math. J.* 170, Theorems 3.15 and 4.3; Mańdziuk 2026, `arXiv:2609.12121`, Theorem 2.1): if $\underline{R}_{\mathbb{C}}(M_{\langle 3, v, w \rangle}) \le r$, then there exists a $B_G$-fixed ideal $[I] \in \mathrm{Slip}_{r, X}$ contained in $\mathrm{Ann}(T)$. Let $F_{101} := I_{101}^\perp \subseteq A \otimes C$ be its $(1, 0, 1)$-inverse system. Then:
1. $T(B^*) \subseteq F_{101}$ and $\dim F_{101} = r = v w + d$ with $d \ge 0$;
2. the weak border apolarity $(201)$ and $(102)$ prolongations satisfy
   $$p_{201} := \dim\ker\big(A \otimes F_{101} \to \Lambda^2 A \otimes C\big) \ge r, \qquad p_{102} := \dim\ker\big(C \otimes F_{101} \to A \otimes \Lambda^2 C\big) \ge r.$$

As a $G$-module, $A \otimes C \cong \mathfrak{gl}(U) \otimes V \otimes W^*$ and $T(B^*) = \mathbb{C}\,\mathrm{Id}_U \otimes V \otimes W^*$. Because $T_V \times T_W$ acts on $V \otimes W^*$ with $v w$ pairwise distinct characters on $\mathbb{C}(v_j \otimes w_i^*)$ ($0 \le i < w$, $0 \le j < v$), every $B_G$-invariant $F_{101}$ containing $T(B^*)$ decomposes canonically as
$$F_{101} = \bigoplus_{i=0}^{w-1} \bigoplus_{j=0}^{v-1} F_{i, j} \otimes v_j \otimes w_i^*, \qquad F_{i, j} = \mathbb{C}\,\mathrm{Id}_U \oplus M_{i, j} \subseteq \mathfrak{gl}(U),$$
where each $M_{i, j} \subseteq \mathfrak{sl}_3$ is a $B_U$-submodule, $\sum_{i, j} \dim M_{i, j} = d$, and unipotent invariance under $B_V \times B_W$ is equivalent to inclusion monotonicity:
$$M_{i, j} \subseteq M_{i, j-1} \quad (j \ge 1), \qquad M_{i, j} \subseteq M_{i-1, j} \quad (i \ge 1).$$

Every $B_U$-submodule of $\mathfrak{sl}_3$ is either one of **16 discrete submodules** (`0`, `1`, `2a`, `2b`, `3ab`, `3ah`, `3bh`, `4_21`, `4_12`, `5b`, `5a`, `5c`, `6a`, `6c`, `7`, `8`) or lies in the **continuous $\mathbb{P}^1$-family $4_{\mathrm{gen}}$** consisting of
$$M_t := \mathfrak{n}_+ \oplus \mathbb{C}\,\mathrm{diag}(a, b, c) \subset \mathfrak{sl}_3 \qquad (a + b + c = 0,\; a \neq b,\; b \neq c),$$
parameterized by $M_t = \mathfrak{n}_+ \oplus \mathbb{C}\,\mathrm{diag}(1, t, -1-t)$ for $t \in \mathbb{C} \setminus \{1, -\frac{1}{2}\}$ together with $M_\infty = \mathfrak{n}_+ \oplus \mathbb{C}\,\mathrm{diag}(0, 1, -1)$ (the two excluded points are $t = 1$, i.e. `4_12` $= \mathfrak{n}_+ \oplus \mathbb{C}\,\mathrm{diag}(1, 1, -2)$, and $t = -\frac{1}{2}$, i.e. `4_21` $= \mathfrak{n}_+ \oplus \mathbb{C}\,\mathrm{diag}(2, -1, -1)$). Note that $M_t \subset 5_b := \mathfrak{b}_+ = \mathfrak{n}_+ \oplus \mathfrak{h}$ for every $M_t \in 4_{\mathrm{gen}}$.

### 1.2 Mańdziuk's $(202)$ Square Test and Rectangular Secant Non-Defectivity

We use Mańdziuk's general square test for $\mathrm{Slip}_{r, X}$ together with its dual inverse-system formulation:

**Proposition 1.1 (Square Test for Rectangular $Y = \mathbb{P}^{3v-1} \times \mathbb{P}^{3w-1}$).**
*Let $2 \le v \le w$ and let $r$ be a positive integer satisfying*
$$r \;\le\; \frac{9\, v w (3 v + 1)}{2(3 v + 3 w - 1)}. \tag{1.1}$$
*If $[I] \in \mathrm{Slip}_{r, X}$ for $X = \mathbb{P}^{3v-1} \times \mathbb{P}^{vw-1} \times \mathbb{P}^{3w-1}$ and $F_{101} = I_{101}^\perp$, then*
$$\mathrm{codim}_{S[X]_{202}}(I_{101} \cdot I_{101}) \;=\; \dim\ker f^{\wedge\wedge}_{F_{101}} - \binom{r}{2} \;\ge\; H_{S[X]/I^2}(2, 0, 2) \;\ge\; r(3 v + 3 w - 1), \tag{1.2}$$
*where $f^{\wedge\wedge}_{F_{101}} : F_{101} \otimes A \otimes C \to \Lambda^2 A \otimes \Lambda^2 C$ is the restriction of the double skew-symmetrization projection $A \otimes C \otimes A \otimes C \to \Lambda^2 A \otimes \Lambda^2 C$.*

*Proof.* Set $Y = \mathbb{P}A \times \mathbb{P}C = \mathbb{P}^{3v-1} \times \mathbb{P}^{3w-1}$, so $\dim Y + 1 = 3 v + 3 w - 1$. By Laface-Massarenti-Rischter (2022, *Rev. Mat. Iberoam.* 38(5):1605-1635; `arXiv:2006.02395`, Theorem 1.1 / Theorem 4.1), the Segre-Veronese variety $\mathrm{SV}_{(d_1, d_2)}^{(n_1, n_2)}$ of $(\mathbb{P}^{n_1} \times \mathbb{P}^{n_2}, \mathcal{O}(d_1, d_2))$ is not-$r$-secant defective for every
$$r \;\le\; \frac{d_j}{n_j + d_j} \cdot \frac{1}{1 + n_1 + n_2} \binom{n_1 + d_1}{d_1}\binom{n_2 + d_2}{d_2}, \qquad \frac{n_j}{d_j} = \max\left\{\frac{n_1}{d_1}, \frac{n_2}{d_2}\right\}.$$
Setting $n_1 = 3 v - 1 \le n_2 = 3 w - 1$ and $(d_1, d_2) = (2, 2)$ gives $j = 2$, $n_2 + d_2 = 3 w + 1$, and
$$\frac{2}{(3 w + 1)(3 v + 3 w - 1)} \binom{3 v + 1}{2}\binom{3 w + 1}{2} = \frac{9\, v w (3 v + 1)}{2(3 v + 3 w - 1)}.$$
Since $\frac{2}{3 w + 1} < 1$, (1.1) also guarantees $r(\dim Y + 1) < h^0(Y, \mathcal{O}_Y(2, 2)) = \dim S[X]_{202}$. Applying Mańdziuk (`arXiv:2609.12121`, Proposition 8.2 / `prop:st_general`) directly to $Y \subset X$ with $(d_1, d_2) = (e_1, e_2) = (2, 2)$ yields $H_{S[X]/I^2}(2, 0, 2) \ge r(3 v + 3 w - 1)$. Since $I_{101} \cdot I_{101} \subseteq (I^2)_{202}$, Mańdziuk's Lemma 5.5 (`lem:partial220ST`, transposed from $(220)$ to $(202)$) gives $\mathrm{codim}_{S[X]_{202}}(I_{101} \cdot I_{101}) = \dim\ker f^{\wedge\wedge}_{F_{101}} - \binom{r}{2} \ge H_{S[X]/I^2}(2, 0, 2)$. $\square$

*Remark 1.2 (Comparison with Mańdziuk's Corollary `c:220test` and Taveira Blomenhofer-Casarotti).*
In Mańdziuk (`arXiv:2609.12121`, Corollary 5.2 / 8.4), the equal-factor case $v = w = n$ is deduced from Proposition `prop:st_general` using $(d_1, d_2) = (1, 2)$ and Abo (2010, Theorem 1.2), which requires $(6 n - 1) r \le 3 n \binom{3 n + 1}{2}$. For rectangular $(v, w)$, applying Proposition `prop:st_general` directly at $(d_1, d_2) = (2, 2)$ via Laface-Massarenti-Rischter (2022, Theorem 1.1) covers every pair $(v, w)$ and every $r$ in Theorems 1 and 2 unconditionally (for $v \ge 4$ and $w \le 1.26 v$, the right-hand side of (1.1) exceeds $1.99\, v w$, whereas our $r < 1.65\, v w$; all nine small formats of Theorem 2 are verified explicitly in `verify.py`, Suite 4). Note also that Taveira Blomenhofer-Casarotti (`arXiv:2312.12335`, Theorem 4.8) proves non-$r$-secant defectivity of $(\mathbb{P}^{3v-1} \times \mathbb{P}^{3w-1}, \mathcal{O}(2, 2))$ up to the even larger cubic bound $\frac{1}{3v+3w-1}\binom{3v+1}{2}\binom{3w+1}{2} - (3v + 3w - 1)$.

### 1.3 Exact $2 \times 2$ Block Decomposition of $f^{\wedge\wedge}_{F_{101}}$

Just as $p_{201}$ and $p_{102}$ decouple by $T_V \times T_W$-weights into singletons and row/column pairs (with invariants $D(M), D'(M), K(M_1, M_2), K'(M_1, M_2)$, and $c_1(M) := K(M, 0)$, $d_1(M) := K'(M, 0)$):
$$p_{201} = \sum_{i=0}^{w-1}\left(\sum_{j=0}^{v-1} D(M_{i, j}) + \sum_{0 \le j_1 < j_2 < v} K(M_{i, j_1}, M_{i, j_2})\right), \quad p_{102} = \sum_{j=0}^{v-1}\left(\sum_{i=0}^{w-1} D'(M_{i, j}) + \sum_{0 \le i_1 < i_2 < w} K'(M_{i_1, j}, M_{i_2, j})\right),$$
the double skew-symmetrization map $f^{\wedge\wedge}_{F_{101}}$ decouples completely into $1 \times 1$, $1 \times 2$, $2 \times 1$, and $2 \times 2$ blocks:

**Proposition 1.3 (Exact $2 \times 2$ Block Decomposition of $f^{\wedge\wedge}_{F_{101}}$).**
*Write $A = \bigoplus_{j=0}^{v-1} A_j$ ($A_j = U^* \otimes \mathbb{C} v_j$) and $C = \bigoplus_{i=0}^{w-1} C_i$ ($C_i = \mathbb{C} w_i^* \otimes U$). Then $f^{\wedge\wedge}_{F_{101}} : F_{101} \otimes A \otimes C \to \Lambda^2 A \otimes \Lambda^2 C$ decomposes as a direct sum over all unordered pairs $(\{i_1, i_2\}, \{j_1, j_2\})$ of $W^*$-indices and $V$-indices:*
$$\dim\ker f^{\wedge\wedge}_{F_{101}} = \sum_{i, j} K_{11}(M_{i, j}) + \sum_i \sum_{j_1 < j_2} K_{12}(M_{i, j_1}, M_{i, j_2}) + \sum_j \sum_{i_1 < i_2} K_{21}(M_{i_1, j}, M_{i_2, j}) + \sum_{\substack{i_1 < i_2 \\ j_1 < j_2}} K_{22}(M_{i_1, j_1}, M_{i_1, j_2}, M_{i_2, j_1}, M_{i_2, j_2}),$$
*where the four finite-dimensional block kernel dimensions are:*
- $K_{11}(M) := \dim\ker\big(F \otimes U^* \otimes U \to \Lambda^2 U^* \otimes \Lambda^2 U\big)$ ($9$-dim codomain);
- $K_{12}(M_0, M_1) := \dim\ker\big((F_0 \otimes A_1 \otimes C_0) \oplus (F_1 \otimes A_0 \otimes C_0) \to (A_0 \otimes A_1) \otimes \Lambda^2 C_0\big)$ ($27$-dim codomain), with signs $+1$ on $F_0$ and $-1$ on $F_1$;
- $K_{21}(M_0, M_1) := K_{12}(M_0^{\mathrm{at}}, M_1^{\mathrm{at}})$ ($27$-dim codomain, swapping $A$ and $C$);
- $K_{22}(M_{00}, M_{01}, M_{10}, M_{11}) := \dim\ker\big(\bigoplus_{a, b \in \{0, 1\}} F_{a, b} \otimes A_{1-b} \otimes C_{1-a} \to (A_0 \otimes A_1) \otimes (C_0 \otimes C_1)\big)$ ($81$-dim codomain), with signs $+1$ on $(0, 0), (1, 1)$ and $-1$ on $(0, 1), (1, 0)$.

*In particular, on the all-zero grid $M_{i, j} = 0$ ($F_{i, j} = \mathbb{C}\,\mathrm{Id}_U$), $K_{11}(0) = 0$, $K_{12}(0, 0) = K_{21}(0, 0) = 1$, and $K_{22}(0, 0, 0, 0) = 2$, summing to the exact baseline identity*
$$w\binom{v}{2} \cdot 1 + v\binom{w}{2} \cdot 1 + \binom{w}{2}\binom{v}{2} \cdot 2 = \frac{v w(v w - 1)}{2} = \binom{v w}{2}.$$

*Proof.* Decompose $\Lambda^2 A = \big(\bigoplus_j \Lambda^2 A_j\big) \oplus \big(\bigoplus_{j_1 < j_2} A_{j_1} \otimes A_{j_2}\big)$ and $\Lambda^2 C = \big(\bigoplus_i \Lambda^2 C_i\big) \oplus \big(\bigoplus_{i_1 < i_2} C_{i_1} \otimes C_{i_2}\big)$. A basis vector of $F_{i_1, j_1} \otimes A_{j_2} \otimes C_{i_2}$ maps purely into the $(\{i_1, i_2\}, \{j_1, j_2\})$ summand of $\Lambda^2 A \otimes \Lambda^2 C$, with the skew-symmetry sign $(-1)^{[i_1 > i_2] + [j_1 > j_2]}$. Thus the map is block-diagonal across unordered multiset pairs $(\{i_1, i_2\}, \{j_1, j_2\})$, yielding the four block types. $\square$

**Lemma 1.4 (Inclusion Monotonicity of Block Kernels).**
*Every block kernel dimension $D, D', K, K', K_{11}, K_{12}, K_{21}, K_{22}$ is monotone non-decreasing in each cell's subspace $M \subseteq \mathfrak{sl}_3$.*

*Proof.* Every block map has the form $\phi : \bigoplus_\alpha (F_\alpha \otimes W_\alpha) \to Z$ where $W_\alpha$ and $Z$ are fixed. Enlarging a single $F_\alpha$ by a $1$-dimensional subspace increases $\dim(\text{domain})$ by $\dim W_\alpha$ and increases $\mathrm{rank}(\phi)$ by at most $\dim W_\alpha$, so $\dim\ker\phi = \dim(\text{domain}) - \mathrm{rank}(\phi)$ cannot decrease. $\square$

---

## 2. Proof of Theorem 1: Sharp Coupled $(201)+(102)+(202)$ Bound

### 2.1 Exact Submodule Table, $6$-Pair Bound, and Exact $\mathbb{Z}[t]$ Closure of $4_{\mathrm{gen}}$

For any $B_U$-submodules $M, M_1, M_2 \subseteq \mathfrak{sl}_3$, define the $2 \times 2$ linear and pairwise excesses
$$L(M) := K_{22}(M, 0, 0, 0) - 2,$$
$$Q_{\mathrm{row}}(M_1, M_2) := K_{22}(M_1, M_2, 0, 0) - 2 - L(M_1) - L(M_2),$$
$$Q_{\mathrm{col}}(M_1, M_2) := K_{22}(M_1, 0, M_2, 0) - 2 - L(M_1) - L(M_2),$$
$$Q_{\mathrm{dia}}(M_1, M_2) := K_{22}(M_1, 0, 0, M_2) - 2 - L(M_1) - L(M_2),$$
and the $1 \times 2$ / $2 \times 1$ pairwise excesses
$$P_{12}(M_1, M_2) := K_{12}(M_1, M_2) - K_{12}(M_1, 0) - K_{12}(0, M_2) + 1,$$
$$P_{21}(M_1, M_2) := K_{21}(M_1, M_2) - K_{21}(M_1, 0) - K_{21}(0, M_2) + 1.$$

Exact $\mathbb{Q}$ computation (`verify.py`, Suites 1-3) produces the complete table of invariants together with the directional integer weight squares $h_r(M)^2$ (rows) and $h_c(M)^2$ (columns):

| $M$ | $m$ | $c_1$ | $d_1$ | $D$ | $D'$ | $L$ | $L - m$ | $K_{11}$ | $K_{12}(M,0)-1$ | $K_{21}(M,0)-1$ | $h_r(M)^2$ | $h_c(M)^2$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0` | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ | $0$ |
| `1` | $1$ | $0$ | $0$ | $1$ | $1$ | $1$ | $0$ | $9$ | $4$ | $4$ | $4$ | $4$ |
| `2a` | $2$ | $0$ | $0$ | $3$ | $3$ | $2$ | $0$ | $18$ | $11$ | $12$ | $13$ | $9$ |
| `2b` | $2$ | $0$ | $0$ | $3$ | $3$ | $2$ | $0$ | $18$ | $12$ | $11$ | $9$ | $13$ |
| `3ab` | $3$ | $0$ | $0$ | $5$ | $5$ | $3$ | $0$ | $27$ | $19$ | $19$ | $19$ | $19$ |
| `3ah` | $3$ | $0$ | $1$ | $6$ | $4$ | $6$ | $3$ | $27$ | $18$ | $21$ | $21$ | $12$ |
| `3bh` | $3$ | $1$ | $0$ | $4$ | $6$ | $6$ | $3$ | $27$ | $21$ | $18$ | $12$ | $21$ |
| `4_21` | $4$ | $0$ | $1$ | $8$ | $7$ | $7$ | $3$ | $36$ | $27$ | $28$ | $27$ | $23$ |
| `4_12` | $4$ | $1$ | $0$ | $7$ | $8$ | $7$ | $3$ | $36$ | $28$ | $27$ | $23$ | $27$ |
| `4_gen` | $4$ | $0$ | $0$ | $7$ | $7$ | $5$ | $1$ | $36$ | $27$ | $27$ | $31$ | $31$ |
| `5b` | $5$ | $1$ | $1$ | $10$ | $10$ | $11$ | $6$ | $45$ | $36$ | $36$ | $31$ | $31$ |
| `5a` | $5$ | $0$ | $0$ | $10$ | $9$ | $8$ | $3$ | $45$ | $35$ | $36$ | $36$ | $33$ |
| `5c` | $5$ | $0$ | $0$ | $9$ | $10$ | $8$ | $3$ | $45$ | $36$ | $35$ | $33$ | $36$ |
| `6a` | $6$ | $1$ | $2$ | $13$ | $12$ | $15$ | $9$ | $54$ | $44$ | $45$ | $39$ | $35$ |
| `6c` | $6$ | $2$ | $1$ | $12$ | $13$ | $15$ | $9$ | $54$ | $45$ | $44$ | $35$ | $39$ |
| `7` | $7$ | $2$ | $2$ | $15$ | $15$ | $19$ | $12$ | $63$ | $53$ | $53$ | $43$ | $43$ |
| `8` | $8$ | $3$ | $3$ | $18$ | $18$ | $25$ | $17$ | $72$ | $62$ | $62$ | $47$ | $47$ |

**Proposition 2.1 (Exact Universal Submodule and $2 \times 2$ Grid Inequalities).**
*For ALL $B_U$-submodules of $\mathfrak{sl}_3$ (including every $M_t \in 4_{\mathrm{gen}}$ with $t \in \mathbb{P}^1 \setminus \{1, -\frac{1}{2}\}$):*
1. *(Exact $\mathbb{Z}[t]$ constancy on $4_{\mathrm{gen}}$)* For every $M_t \in 4_{\mathrm{gen}}$ and every comparable $N$ (note that in any decreasing grid, two cells in the same row or same column are comparable, and two cells both in $4_{\mathrm{gen}}$ in the same row or column must be equal: $M_t = M_s$ since both have dimension $4$):
   - $D(M_t) = D'(M_t) = 7$, $K_{11}(M_t) = 36$, $L(M_t) = 5$, $c_1(M_t) = d_1(M_t) = 0$, $K_{12}(M_t, 0) = K_{21}(M_t, 0) = 28$;
   - all $13$ row pairs and $13$ column pairs $(M_t, N)$ have constant kernel dimensions for $K, K', K_{12}, K_{21}, K_{22}$ over all $t \in \mathbb{P}^1 \setminus \{1, -\frac{1}{2}\}$.
2. *(Monotonicity)* $M_1 \subseteq M_2 \implies h_r(M_1) \le h_r(M_2)$ and $h_c(M_1) \le h_c(M_2)$.
3. *(Coupled pairwise upper bounds)* For all comparable $(M_1, M_2)$,
   $$K(M_1, M_2) \le c_1(M_1) + c_1(M_2) + \frac{21}{47} h_r(M_1) h_r(M_2), \qquad K'(M_1, M_2) \le d_1(M_1) + d_1(M_2) + \frac{21}{47} h_c(M_1) h_c(M_2),$$
   $$Q_{\mathrm{row}}(M_1, M_2) \le h_r(M_1) h_r(M_2), \qquad Q_{\mathrm{col}}(M_1, M_2) \le h_c(M_1) h_c(M_2),$$
   $$P_{12}(M_1, M_2) \le \frac{5}{4} h_r(M_1) h_r(M_2), \qquad P_{21}(M_1, M_2) \le \frac{5}{4} h_c(M_1) h_c(M_2).$$
4. *(Exact $6$-pair upper bound on all decreasing $2 \times 2$ grids)* For every decreasing $2 \times 2$ grid $(a, b; c, d)$ ($a \supseteq b, c \supseteq d$),
   $$K_{22}(a, b, c, d) - 2 \;\le\; L(a) + L(b) + L(c) + L(d) + h_r(a) h_r(b) + h_r(c) h_r(d) + h_c(a) h_c(c) + h_c(b) h_c(d) + 3 m_a m_d + 3 m_b m_c.$$
5. *(Exact diagonal cancellation and negative linear net)* For every $B_U$-submodule $M$ of dimension $m$:
   $$D(M) - \frac{21}{94} h_r(M)^2 \le m, \qquad D'(M) - \frac{21}{94} h_c(M)^2 \le m,$$
   $$\big(K_{12}(M, 0) - 1\big) - L(M) - \frac{1}{2} h_c(M)^2 - 3 m \le -\frac{3}{4} m, \qquad \big(K_{21}(M, 0) - 1\big) - L(M) - \frac{1}{2} h_r(M)^2 - 3 m \le -\frac{3}{4} m,$$
   $$K_{11}(M) - L(M) - \frac{9}{2} m \le \frac{7}{2} m.$$

*Proof.* Verified with zero floating-point arithmetic in [`verify.py`](verify.py):
- **Suite 1** checks all $256$ discrete pairs, $126$ poset inclusion edges, and all rows of (2), (3), (5) in exact $\mathbb{Q}$ arithmetic.
- **Suite 2** verifies (4) directly in exact $\mathbb{Q}$ arithmetic on all $3{,}850$ discrete decreasing $2 \times 2$ grids (indeed with exact $Q_{\mathrm{row}}, Q_{\mathrm{col}}, Q_{\mathrm{dia}}$ and max excess $= 0$), AND verifies all $827$ decreasing $3$- and $4$-cell $2 \times 2$ grids containing at least one cell in $4_{\mathrm{gen}}$ under pure inclusion replacement $4_{\mathrm{gen}} \mapsto 5_b$ inside $K_{22}$ (Lemma 1.4), which holds simultaneously even when incomparable cells carry distinct parameters $t \neq s$.
- **Suite 3** runs exact fraction-free Gaussian elimination over $\mathbb{Z}[t]$ on all single-cell and comparable $2$-cell matrices involving $M_t \in 4_{\mathrm{gen}}$ ($D_{201}, D_{102}, K_{11}, L$, $26$ matrices for $K_{201}/K_{102}$, $26$ for $K_{12}/K_{21}$, and $24$ for $K_{22}$). Every non-constant pivot or scaling factor divides a power of $(t - 1)(2 t + 1)$ (whose roots are precisely the two excluded submodules `4_12` and `4_21`), and $t = \infty$ matches identically over $\mathbb{Q}$. Together Suites 2 and 3 partition every possible decreasing $2 \times 2$ grid with zero gaps. $\square$

### 2.2 Exact Finite-$(v, w)$ Coupled Inequality and Directional Young Diagram Bounds

Suppose $\underline{R}_{\mathbb{C}}(M_{\langle 3, v, w \rangle}) \le r = v w + d$ for $v, w$ with $v + w \ge 7$ and $r$ satisfying (1.1), with $B_G$-fixed grid $(M_{i, j})$ of total dimension $d = \sum_{i, j} m_{i, j}$. Define the grid totals
$$C := \sum_{i, j} c_1(M_{i, j}), \qquad D := \sum_{i, j} d_1(M_{i, j}), \qquad \Lambda := \sum_{i, j} \big(L(M_{i, j}) - m_{i, j}\big),$$
and the row/column $\ell^2$-norms
$$X := \sqrt{\sum_{i=0}^{w-1} \left(\sum_{j=0}^{v-1} h_r(M_{i, j})\right)^2}, \qquad Y := \sqrt{\sum_{j=0}^{v-1} \left(\sum_{i=0}^{w-1} h_c(M_{i, j})\right)^2}.$$

**Step 1 (Exact lower bounds on $X$ and $Y$ from $(201)$ and $(102)$).**
Applying Proposition 2.1(3) and (5) to $p_{201}$:
$$v w + d \le p_{201} \le (v - 1) C + \frac{21}{94} X^2 + \sum_{i, j} \left(D(M_{i, j}) - \frac{21}{94} h_r(M_{i, j})^2\right) \le (v - 1) C + \frac{21}{94} X^2 + d.$$
The $+d$ terms cancel identically, and $(v - 1) C \le v C$ yields
$$X \;\ge\; \sqrt{\frac{94}{21}\big(v w - v C\big)_+}, \qquad Y \;\ge\; \sqrt{\frac{94}{21}\big(v w - w D\big)_+}. \tag{2.1}$$

**Step 2 (Exact finite-$(v, w)$ upper bound on $\mathrm{codim}_{202}$).**
Subtracting the all-zero baseline $\binom{vw}{2}$ from Proposition 1.3 (using $\binom{vw+d}{2} - \binom{vw}{2} = v w d + \frac{1}{2} d^2 - \frac{1}{2} d$) and substituting Proposition 2.1(3)-(4):
- the $L$-terms contribute $(v - 1)(w - 1)\sum L - v w d = v w\,\Lambda - (v - 1)\sum L - (w - 1)\sum L - \sum L$;
- the row-pair $h_r h_r$ terms from $K_{22}$ and $P_{12}$ contribute at most
  $$\left(w - 1 + \frac{5}{4}\right)\sum_i \sum_{j_1 < j_2} h_r(M_{i, j_1}) h_r(M_{i, j_2}) = \frac{w + \frac{1}{4}}{2} X^2 - \frac{w + \frac{1}{4}}{2} \sum_{i, j} h_r(M_{i, j})^2 \;\le\; \frac{w + \frac{1}{4}}{2} X^2 - \frac{w - 1}{2}\sum_{i, j} h_r(M_{i, j})^2,$$
  and symmetrically $\frac{v + \frac{1}{4}}{2} Y^2 - \frac{v - 1}{2}\sum_{i, j} h_c(M_{i, j})^2$ for columns;
- each unordered diagonal pair appears once in $\sum_{i_1 < i_2, j_1 < j_2} (3 m_a m_d + 3 m_b m_c) \le \frac{3}{2} d^2$, so subtracting $\frac{1}{2} d^2 - \frac{1}{2} d$ leaves at most $d^2 + \frac{1}{2} d$;
- comparing against the target RHS of (1.2), namely $(3 v + 3 w - 1)(v w + d) = 3(v + w) v w - v w + 3(v - 1) d + 3(w - 1) d + 5 d$, and collecting the $(v - 1)$, $(w - 1)$, and $O(1)$ linear coefficients using Proposition 2.1(5) gives a total linear residual of at most
  $$\left(-\frac{3}{4}(v - 1) - \frac{3}{4}(w - 1) + \frac{7}{2}\right) d = \frac{20 - 3(v + w)}{4} d \;\le\; 0 \qquad \text{for all } v + w \ge 7.$$

Hence, with **zero** remaining linear error terms, (1.2) forces the exact finite-$(v, w)$ inequality
$$v w\,\Lambda + \frac{w + \frac{1}{4}}{2} X^2 + \frac{v + \frac{1}{4}}{2} Y^2 + d^2 + v w \;\ge\; 3(v + w) v w. \tag{2.2}$$

**Step 3 (Directional Weighted Young Diagram Inequalities).**
Recall the weighted decreasing-array inequality (Conner-Harper-Landsberg / Young diagram level-set decomposition): for any weakly decreasing array $(w_{i, j}) \in [0, w_{\max}]^{w \times v}$ with sum $W = \sum_{i, j} w_{i, j}$, row sums $R_i$, and column sums $C_j$,
$$\sqrt{\sum_i R_i^2} + \sqrt{\sum_j C_j^2} \;\le\; W + \sqrt{w_{\max} W} + \frac{w_{\max}}{2}.$$
For any fixed $\tau \ge 1$, define three monotone non-decreasing weights on the $17$ submodules:
$$w_1(M) := \max\big(h_r(M), h_c(M)\big), \qquad w_{\mathrm{inv}}(M) := \max\big(\tau h_r(M), h_c(M)\big), \qquad w_\tau(M) := \max\big(h_r(M), \tau h_c(M)\big).$$
By Proposition 2.1(2), all three arrays $(w_*(M_{i, j}))$ are weakly decreasing, with maxima $\sqrt{47}$, $\tau\sqrt{47}$, and $\tau\sqrt{47}$ respectively. Because $h_r \le w_1$, $h_c \le w_1$, $\tau h_r \le w_{\mathrm{inv}}$, $h_c \le w_{\mathrm{inv}}$, $h_r \le w_\tau$, and $\tau h_c \le w_\tau$ pointwise, setting $H_* := \sum_{i, j} w_*(M_{i, j})$ and applying AM-GM ($\sqrt{w_{\max} H_*} \le \frac{H_*}{2\lambda} + \frac{\lambda}{2} w_{\max}$ for any $\lambda > 0$) yields three simultaneous affine upper bounds on $(X, Y)$:
$$X + Y \;\le\; \left(1 + \frac{1}{2\lambda_1}\right) H_1 + \frac{\lambda_1 + 1}{2}\sqrt{47} \;=:\; H_1^{\mathrm{eff}}, \tag{2.3a}$$
$$\tau X + Y \;\le\; \left(1 + \frac{1}{2\lambda_2}\right) H_{\mathrm{inv}} + \frac{\lambda_2 + 1}{2}\tau\sqrt{47} \;=:\; H_{\mathrm{inv}}^{\mathrm{eff}}, \tag{2.3b}$$
$$X + \tau Y \;\le\; \left(1 + \frac{1}{2\lambda_2}\right) H_\tau + \frac{\lambda_2 + 1}{2}\tau\sqrt{47} \;=:\; H_\tau^{\mathrm{eff}}. \tag{2.3c}$$

### 2.3 Three-Triangle Joint-Convexity Reduction and Exact Rational Bernstein Proof

Divide (2.2) by $v^3$, writing $\alpha := w / v \ge 1$, $t := 1 / \sqrt{v}$, $c := d / v$, $x := X / v$, $y := Y / v$, and normalize the grid composition by $p_M := \frac{1}{d}\sum_{M_{i,j} = M} m_{i, j}$ ($p \in \Delta_{16}$, the probability simplex on the $16$ nonzero submodules). Then (2.2) reads
$$\alpha \frac{\Lambda}{v} + q_x x^2 + q_y y^2 + (c^2 + \alpha) t^2 \;\ge\; 3(1 + \alpha)\alpha, \qquad q_x := \frac{\alpha + t^2 / 4}{2}, \quad q_y := \frac{1 + t^2 / 4}{2}, \tag{2.4}$$
subject to $(x, y)$ lying in the nonempty polygon
$$P := \big\{(x, y) : x \ge x_m,\; y \ge y_m,\; x + y \le h_1^{\mathrm{eff}},\; \tau x + y \le h_{\mathrm{inv}}^{\mathrm{eff}},\; x + \tau y \le h_\tau^{\mathrm{eff}}\big\},$$
where $x_m := \sqrt{\frac{94}{21}(\alpha - C/v)_+}$ and $y_m := \sqrt{\frac{94}{21}(\alpha - \alpha D/v)_+}$.

Instead of tracking interior vertices of the $5$-sided polygon $P$, we relax $P$ to three elementary right triangles $P \subseteq P_1$, $P \subseteq P_{\mathrm{inv}}$, and $P \subseteq P_\tau$, obtained by keeping a single upper affine inequality at a time:
- $P_1 := \{x \ge x_m,\; y \ge y_m,\; x + y \le h_1^{\mathrm{eff}}\}$: since $(x, y) \mapsto q_x x^2 + q_y y^2$ is strictly increasing in both $x, y \ge 0$ and convex, its maximum over $P_1$ is attained at one of the two upper vertices $(x_m, h_1^{\mathrm{eff}} - x_m)$ or $(h_1^{\mathrm{eff}} - y_m, y_m)$.
- $P_{\mathrm{inv}} := \{x \ge x_m,\; y \ge y_m,\; \tau x + y \le h_{\mathrm{inv}}^{\mathrm{eff}}\}$: its maximum is attained at $(x_m, h_{\mathrm{inv}}^{\mathrm{eff}} - \tau x_m)$ or $((h_{\mathrm{inv}}^{\mathrm{eff}} - y_m)/\tau, y_m)$.
- $P_\tau := \{x \ge x_m,\; y \ge y_m,\; x + \tau y \le h_\tau^{\mathrm{eff}}\}$: its maximum is attained at $(x_m, (h_\tau^{\mathrm{eff}} - x_m)/\tau)$ or $(h_\tau^{\mathrm{eff}} - \tau y_m, y_m)$.

Define on the entire halfspace $\{C/v < \alpha\}$ (resp. $\{D/v < 1\}$):
$$\Phi_1(C/v, \Lambda/v, h; \tau_v) := \alpha \frac{\Lambda}{v} + q_x x_m^2 + q_y\big((h - \tau_v x_m)_+\big)^2 + (c^2 + \alpha) t^2,$$
$$\Phi_2(D/v, \Lambda/v, h; \tau_v) := \alpha \frac{\Lambda}{v} + q_x\big((h - \tau_v y_m)_+\big)^2 + q_y y_m^2 + (c^2 + \alpha) t^2.$$
Then:
- on $P_1$, (2.4) requires $\max\big(\Phi_1(C/v, \Lambda/v, h_1^{\mathrm{eff}}; 1),\; \Phi_2(D/v, \Lambda/v, h_1^{\mathrm{eff}}; 1)\big) \ge 3(1 + \alpha)\alpha$;
- on $P_{\mathrm{inv}}$, (2.4) requires $\max\big(\Phi_1(C/v, \Lambda/v, h_{\mathrm{inv}}^{\mathrm{eff}}; \tau),\; \Phi_2(D/v, \Lambda/v, h_{\mathrm{inv}}^{\mathrm{eff}}/\tau; 1/\tau)\big) \ge 3(1 + \alpha)\alpha$;
- on $P_\tau$, (2.4) requires $\max\big(\Phi_1(C/v, \Lambda/v, h_\tau^{\mathrm{eff}}/\tau; 1/\tau),\; \Phi_2(D/v, \Lambda/v, h_\tau^{\mathrm{eff}}; \tau)\big) \ge 3(1 + \alpha)\alpha$.

**Lemma 2.2 (Global Joint Convexity of $\Phi_1$ and $\Phi_2$).**
*On the entire halfspace $\{C/v < \alpha\}$, the function $(C/v, \Lambda/v, h) \mapsto \Phi_1(C/v, \Lambda/v, h; \tau_v)$ is jointly convex. Symmetrically, on the entire halfspace $\{D/v < 1\}$, $(D/v, \Lambda/v, h) \mapsto \Phi_2(D/v, \Lambda/v, h; \tau_v)$ is jointly convex.*

*Proof.* Write $u = C/v$ and $\rho_2 = 94/21$. The terms $\alpha \Lambda/v$, $q_x x_m^2 = q_x \rho_2 (\alpha - u)$, and $(c^2 + \alpha) t^2$ are affine in $(u, \Lambda, h)$. Meanwhile, $u \mapsto \sqrt{\rho_2(\alpha - u)}$ is concave on $\{u < \alpha\}$, so $g(u, h) := h - \tau_v \sqrt{\rho_2(\alpha - u)}$ is jointly convex on $\{u < \alpha\}$. Because $\varphi(z) := (z_+)^2$ is convex and non-decreasing on $\mathbb{R}$, the composition $q_y \varphi(g(u, h)) = q_y((h - \tau_v x_m)_+)^2$ is jointly convex on all of $\{u < \alpha\}$ (without needing convexity of $\{g \ge 0\}$). The proof for $\Phi_2$ on $\{D/v < 1\}$ is identical. $\square$

**Proof of Theorem 1.**
Set $d_0(v, w) := (c^* - \frac{3}{4}) v + \frac{3}{4} w - \frac{5}{2}\sqrt{v}$ and $r_0 := \lceil v w + d_0(v, w) \rceil$.
- **Case 1 ($2 \le v \le 58$):** By Landsberg-Ottaviani (2015, *Theory Comput.* 11:285-298), $\underline{R}_{\mathbb{C}}(M_{\langle 3, v, w \rangle}) \ge v w + 2 w$. For $v \le 58$ and $w \ge v$,
  $$d_0(v, w) - 2 w = \left(c^* - \frac{3}{4}\right) v - \frac{5}{4} w - \frac{5}{2}\sqrt{v} \;\le\; (c^* - 2) v - \frac{5}{2}\sqrt{v} < 0,$$
  since $(c^* - 2)^2 \cdot 58 < \frac{25}{4}$ (`verify.py`, Suite 4). Hence $r_0 \le v w + 2 w \le \underline{R}_{\mathbb{C}}(M_{\langle 3, v, w \rangle})$.
- **Case 2 ($v \ge 57$ and $1 \le \alpha = w / v \le \frac{63}{50} = 1.26$):** Suppose for contradiction that $\underline{R}_{\mathbb{C}}(M_{\langle 3, v, w \rangle}) \le r_0 - 1$. Set $r := r_0 - 1 = v w + d$. Then $d \in [d_0 - 1, d_0)$, so $c := d / v$ satisfies $c_0 - t^2 \le c < c_0$, where $c_0(\alpha, t) := c^* + \frac{3}{4}(\alpha - 1) - \frac{5}{2} t$ and $t = 1/\sqrt{v} \in (0, \frac{2}{15}]$ (since $56.25 < 57$). Moreover, $r < v w + d_0 < 1.05\, v w < 1.99\, v w < \frac{9 v w (3 v + 1)}{2(3 v + 3 w - 1)}$, so Proposition 1.1 applies unconditionally, and $v + w \ge 114 \ge 7$, so (2.4) holds.

Fix $\tau = \frac{5}{4}$, $s_{\mathrm{cut}} = \frac{7}{10}$, $\lambda_1 = \frac{11}{20}\sqrt{v}$, and $\lambda_2 = \frac{7}{10}\sqrt{v}$. Cover the probability simplex $\Delta_{16}$ by three convex regions:
- **Region A** ($\{p : p_{3bh} \le s_{\mathrm{cut}} \text{ and } p_{3ah} \le s_{\mathrm{cut}}\}$): we use the triangle $P_1$. Because Region A is contained in $\{p_{3bh} \le s_{\mathrm{cut}}\}$ (whose $30$ extreme points are the $15$ vertices $M \neq 3bh$ and the $15$ cut points $(1 - s_{\mathrm{cut}}) M + s_{\mathrm{cut}}\, 3bh$), certifying $\Phi_1(\cdot, h_1^{\mathrm{eff}}; 1) < 3(1+\alpha)\alpha$ on those $30$ points bounds the first vertex of $P_1$. Symmetrically, Region A is contained in $\{p_{3ah} \le s_{\mathrm{cut}}\}$ ($30$ extreme points), certifying $\Phi_2(\cdot, h_1^{\mathrm{eff}}; 1) < 3(1+\alpha)\alpha$ on the second vertex of $P_1$.
- **Region B** ($\{p : p_{3bh} \ge s_{\mathrm{cut}}\}$, $16$ extreme points: $3bh$ and $(1 - s_{\mathrm{cut}}) M + s_{\mathrm{cut}}\, 3bh$ for $M \neq 3bh$): we use the triangle $P_{\mathrm{inv}}$ and certify BOTH vertices $\Phi_1(\cdot, h_{\mathrm{inv}}^{\mathrm{eff}}; \tau) < 3(1+\alpha)\alpha$ ($16$ points) and $\Phi_2(\cdot, h_{\mathrm{inv}}^{\mathrm{eff}}/\tau; 1/\tau) < 3(1+\alpha)\alpha$ ($16$ points).
- **Region C** ($\{p : p_{3ah} \ge s_{\mathrm{cut}}\}$, $16$ extreme points: $3ah$ and $(1 - s_{\mathrm{cut}}) M + s_{\mathrm{cut}}\, 3ah$ for $M \neq 3ah$): we use the triangle $P_\tau$ and certify BOTH vertices $\Phi_2(\cdot, h_\tau^{\mathrm{eff}}; \tau) < 3(1+\alpha)\alpha$ ($16$ points) and $\Phi_1(\cdot, h_\tau^{\mathrm{eff}}/\tau; 1/\tau) < 3(1+\alpha)\alpha$ ($16$ points).

Notice $\mathrm{Region\ A} \cup \mathrm{Region\ B} \cup \mathrm{Region\ C} = \Delta_{16}$, yielding $30 + 30 + 32 + 32 = 124$ extreme-point cases in total.

For every one of the $124$ extreme-point cases and every $c \in [c_0 - t^2, c_0]$:
- Using $c \in [c_0 - t^2, c_0]$ (with $c_0 - t^2 > 0$ on $[1, \frac{63}{50}] \times [0, \frac{2}{15}]$), we have $h^{\mathrm{eff}}(c_0 - t^2) \le h^{\mathrm{eff}}(c) \le h^{\mathrm{eff}}(c_0)$, $x_m(c)^2 \le \rho_2(\alpha - \gamma_C(c_0 - t^2))$, and $x_m(c) \ge x_m(c_0)$ (and symmetrically for $y_m$).
- Because $\sqrt{\rho_2(\alpha - \gamma_C c_0(\alpha, t))}$ is jointly concave in $(\alpha, t)$, it is bounded below on $[1, \frac{63}{50}] \times [0, \frac{2}{15}]$ by its bilinear interpolant on the four corners; similarly $y_m(c_0) = \sqrt{\alpha}\cdot\sqrt{\rho_2(1 - \gamma_D c_0)}$ is bounded below by the product of the secant lower bound of $\sqrt{\alpha}$ and the four-corner bilinear lower bound of $\sqrt{\rho_2(1 - \gamma_D c_0)}$.
- Substituting these exact lower bounds into the negative cross term $-2\tau_v h^{\mathrm{eff}} x_m$ (resp. $-2\tau_v h^{\mathrm{eff}} y_m$) yields an explicit bivariate polynomial $P_e(s, u)$ on $[0, 1]^2$ (with $\alpha = 1 + \frac{13}{50} s$, $t = \frac{2}{15} u$) satisfying $\Phi_e - 3(1 + \alpha)\alpha \le P_e(s, u)$ throughout $[0, 1]^2$.

Suite 4 of [`verify.py`](verify.py) certifies in **pure exact rational interval arithmetic** across all $124$ extreme-point cases that:
1. every corner radicand satisfies $C/v < \alpha$ (resp. $D/v < 1$) (hence throughout $\Delta_{16}$ by affinity) and every tensor-product Bernstein coefficient of $h^{\mathrm{eff}}(c_0 - t^2)$ and of $h^{\mathrm{eff}}(c_0 - t^2)^2 - \tau_v^2 x_m(c_0 - t^2)^2$ (resp. $y_m$) is strictly positive, confirming $((h^{\mathrm{eff}} - \tau_v x_m)_+)^2 = (h^{\mathrm{eff}} - \tau_v x_m)^2$ at every extreme point on $[0, 1]^2$;
2. at the two binding vertices `B1-I:8` and `B2-I:8`, the constant term $P_e(0, 0) = \Phi_8(c^*) - 6 = 0$ vanishes identically by the exact quartic defining $c^*$, and every Bernstein coefficient $B_{p, q}$ with $(p, q) \neq (0, 0)$ is strictly negative;
3. at all remaining $122$ extreme-point cases, every Bernstein coefficient $B_{p, q}$ is strictly negative.

Since $u = \frac{15}{2\sqrt{v}} > 0$, we have $(s, u) \neq (0, 0)$, so $P_e(s, u) < 0$ at every extreme point of the covering convex polytope for whichever region (A, B, or C) contains $p$. By Lemma 2.2, $\max_{(x, y) \in P} (q_x x^2 + q_y y^2)$ fails (2.4) at every $p \in \Delta_{16}$, contradiction. Thus $\underline{R}_{\mathbb{C}}(M_{\langle 3, v, w \rangle}) \ge r_0$. $\square$

### 2.4 Sharpness, Exact Crossovers, and Comparison to Prior Art

- **Closed-form crossover vs. Conner-Harper-Landsberg ($n^2 + 2 n + 1$):** At $v = w = n$, $c^* n - \frac{5}{2}\sqrt{n} > 2 n + 1$ for all $n \ge 65$ (verified in exact $\mathbb{Q}$ arithmetic in Suite 4d: $(c_{\mathrm{lo}} - 2)\cdot 65 - 1 > \frac{5}{2}\sqrt{65}$).
- **Direct finite-$n$ crossover ($n_0 = 59$):** Evaluating the exact finite-$n$ coupled bound directly at $n = 59$, $r = 59^2 + 2\cdot 59 + 1 = 3600$ ($d = 119$) with $s_{\mathrm{cut}} = \frac{3}{4}$, $\tau = \frac{5}{4}$, $\lambda_1 = 4.22$, $\lambda_2 = 5.38$ strictly refutes $r = 3600$ across all three covering triangles (`62` extreme-point checks by symmetry in `verify.py`, Suite 4d), proving $\underline{R}_{\mathbb{C}}(M_{\langle 3, 59, 59 \rangle}) \ge 3601$.
- **Asymptotic sharpness (asymmetric full-$\mathfrak{sl}_3$ hook):** Placing full $\mathfrak{sl}_3$ ($m = 8$) on a hook of horizontal arm $a$ and vertical leg $b$ ($d = 8(a + b - 1)$) gives $p_{201}/n^2 \sim \frac{21}{2}(a/n)^2 + 3(a + b)/n$, $p_{102}/n^2 \sim \frac{21}{2}(b/n)^2 + 3(a + b)/n$, and $\mathrm{codim}_{202}/n^3 \sim 17(a + b)/n + \frac{47}{2}((a/n)^2 + (b/n)^2)$. Pushing $b/n$ down to the $(102)$ boundary $\sqrt{\frac{2}{21}(1 - 3 s)}$ with $s = (a + b)/n$ makes $\mathrm{codim}_{202}/n^3 = \Phi_8(8 s) = 6$ at the exact root $c^* = 8 s^* = 2.327649895377\dots$ ($a/n \approx 0.18090$, $b/n \approx 0.11006$). Suite 4e verifies explicitly at $n = 1000$, $a = 181$, $b = 111$ ($d / n = 2.328$) that $(201)$, $(102)$, and partial $(202)$ all pass.
- **Comparison table ($M_{\langle 3, n, n \rangle}$ and rectangular cone $M_{\langle 3, v, \alpha v \rangle}$):**

| Method | $M_{\langle 3, n, n \rangle}$ lower bound | Crossover $> n^2 + 2n + 1$ | Rectangular cone beating LO |
|---|---|---|---|
| Landsberg-Ottaviani (2015) | $n^2 + 2 n$ | never | none |
| Conner-Harper-Landsberg (2023, Thm 1.6) | $n^2 + (2.157532 - \varepsilon) n + 1$ ($n^2+2n+1$ for $n \ge 21$) | large $n(\varepsilon)$ | none |
| Explicit weak border apolarity $(201)+(102)$ | $n^2 + 2.157532\, n - 2.5\sqrt{n}$ | $n \ge 265$ (direct $n \ge 197$) | $1 \le w / v < 1.125$ |
| **This work: coupled $(201)+(102)+(202)$** | **$n^2 + 2.327650\, n - 2.5\sqrt{n}$** | **$n \ge 65$ (direct $n \ge 59$)** | **$1 \le w / v \le 1.26$ (asym. $< 1.26219$)** |

---

## 3. Proof of Theorem 2: Exact Small-Format World Records for $M_{\langle 3, v, w \rangle}$

**Theorem 2.** *Over $\mathbb{C}$, the border ranks of small-format $M_{\langle 3, v, w \rangle}$ tensors satisfy:*

| Format $(3, v, w)$ | LO $(v+2)w$ | CHL formula $n^2+2n+1$ | Tested $r$ | LMR (1.1) cap | Grids enumerated | Pass $(201)\&(102)$ | Pass $(202)$ | Max $\mathrm{codim}_{202}$ vs. target | **Proved $\underline{R}_{\mathbb{C}}$** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $(3, 3, 3)$ | $15$ | $16$ | $16$ | $23.8$ | $158$ | $8$ | **$0$** | $267 < 272$ | **$\ge 17$** (recovers CHL / Mańdziuk) |
| $(3, 4, 4)$ | $24$ | $25^*$ | $25$ | $40.6$ | $732$ | $10$ | **$0$** | $560 < 575$ | **$\ge 26$** |
| $(3, 4, 5)$ | $30$ | -- | $30$ | $45.0$ | $1{,}461$ | $15$ | **$0$** | $755 < 780$ | **$\ge 31$** |
| $(3, 5, 5)$ | $35$ | $36^*$ | $36$ | $62.0$ | $2{,}907$ | $12$ | **$0$** | $1010 < 1044$ | **$\ge 37$** |
| $(3, 5, 6)$ | $42$ | -- | $42$ | $67.5$ | $5{,}524$ | $17$ | **$0$** | $1297 < 1344$ | **$\ge 43$** |
| $(3, 6, 6)$ | $48$ | $49^*$ | $49$ | $87.9$ | $10{,}423$ | $9$ | **$0$** | $1530 < 1715$ | **$\ge 50$** |
| $(3, 6, 7)$ | $56$ | -- | $56$ | $94.5$ | $19{,}070$ | $16$ | **$0$** | $2076 < 2128$ | **$\ge 57$** |
| $(3, 7, 7)$ | $63$ | $64^*$ | $64$ | $118.4$ | $34{,}679$ | $7$ | **$0$** | $2394 < 2624$ | **$\ge 65$** |
| $(3, 8, 8)$ | $80$ | $81^*$ | $82$ | $154.7$ | $186{,}352$ | $111$ | **$0$** | $3775 < 3854$ | **$\ge 83$** |

*$^*$Conner-Harper-Landsberg (2023) proved $\underline{R}_{\mathbb{C}}(M_{\langle 3, n, n \rangle}) \ge n^2 + 2 n + 1$ only for $n \ge 21$ (and $\ge 17$ for $n = 3$); thus all eight formats $(4, 4)$ through $(8, 8)$ improve over the previously known small-format bounds, with $(8, 8)$ exceeding LO by $+3$ and $n^2 + 2 n + 1$ by $+2$.*

*Proof (Rigorous Treatment of the Continuous Family $4_{\mathrm{gen}}$).*
For each $(v, w, r)$ in the table, $r$ satisfies the LMR non-secant-defectivity condition (1.1) by a wide margin (`verify.py`, Suite 4f), so Proposition 1.1 applies. Suite 5 of [`verify.py`](verify.py) exhaustively enumerates all $w \times v$ decreasing grids over the $17$-element poset (all $16$ discrete submodules plus the symbolic family $4_{\mathrm{gen}}$, allowing every inclusion $4_{\mathrm{gen}} \subseteq \{5_b, 5a, 5c, 6a, 6c, 7, 8\}$ and $\{0, 1, 2a, 2b, 3ab\} \subseteq 4_{\mathrm{gen}}$) of total dimension $d = r - v w$. For each grid:
1. On every $1$-cell block ($D_{201}, D_{102}, K_{11}, K_{22}(M, 0, 0, 0)$) and every $2$-cell row/column block ($K_{201}, K_{102}, K_{12}, K_{21}, K_{22}(M_1, M_2, 0, 0), K_{22}(M_1, 0, M_2, 0)$), any grid entry in $4_{\mathrm{gen}}$ has exact constant kernel dimension over all $t \in \mathbb{P}^1 \setminus \{1, -\frac{1}{2}\}$ by Suite 3 (and in any decreasing $2 \times 2$ block with exactly $2$ nonzero cells, monotonicity forces those $2$ cells to lie in the same row or same column).
2. On every $3$- or $4$-cell $2 \times 2$ block containing at least one cell in $4_{\mathrm{gen}}$, `get_K22_rigorous` replaces every $4_{\mathrm{gen}}$ entry by $5_b$, giving a valid upper bound on $K_{22}$ by Lemma 1.4 even when incomparable cells carry distinct parameters $t \neq s$.

In all nine formats, **zero** grids survive $(201) \ge r$, $(102) \ge r$, and $\mathrm{codim}_{202} \ge r(3 v + 3 w - 1)$ even under this rigorous upper bound. Hence $\underline{R}_{\mathbb{C}}(M_{\langle 3, v, w \rangle}) \ge r + 1$. $\square$

---

## 4. Honest Barrier Diagnostics

To delimit the exact reach of current beyond-weak-border-apolarity techniques, we record four verified barriers:

1. **$M_{\langle 3, 3, 3 \rangle}$ at $r = 17$ under Mańdziuk's square and higher-degree tests:**
   - Out of $148$ discrete $(210)/(120)$-passing $F_{110}$ candidates ($4{,}161$ triples in `surv_17.txt`), filtering by partial $(220), (202), (022) \ge 289$ reduces the triples to $29$ survivors, all with $F_{110} = [2a, 2a, 0 \mid 2a, 2a, 0 \mid 0, 0, 0]$ ($\mathrm{codim}_{220} = 296 \ge 289$), $F_{011} = [2b, 2b, 0 \mid 2b, 2b, 0 \mid 0, 0, 0]$ ($\mathrm{codim}_{022} = 296 \ge 289$), and $29$ choices of $F_{101}$ (for example $[5_b, 3bh, 0 \mid 0, 0, 0 \mid 0, 0, 0]$ with $\mathrm{codim}_{202} = 304$, verified over $\mathbb{Q}$ in `verify.py`, Suite 6).
   - All $29$ surviving triples pass all three partial $(211)/(121)/(112)$ square tests (codimensions $530$ to $548 \ge 425$). On the representative triple, $(320)$ and $(230)$ give $406, 490 \ge 289$, partial $(221)$ gives $670 \ge 425$, and $712$ split $B_G$-fixed $F_{020}$ extensions pass $(030) \ge 17$, $(040) \ge 153$ (max $236$), and $(130) \ge 289$ (max $431$). Thus single-mode and degree-4 square tests alone do not reach $\underline{R}_{\mathbb{C}}(M_{\langle 3, 3, 3 \rangle}) \ge 18$.
2. **$M_{\langle 2, 3, 4 \rangle}$ at $r = 17$:**
   - Sampling $38$ surviving $(F_{101}, F_{110})$ pairs under Mańdziuk's partial $(211)$ square test (target $17 \cdot 24 = 408$) yields codimensions in $[494, 525]$ with $0$ eliminations.
3. **Doležálek-Michałek higher tangency flattenings (`arXiv:2602.12762`) on $M_{\langle 3, 3, 3 \rangle}$:**
   - For $M_{\langle n, n, n \rangle}$, the $W^*$ and $W$ indices are passive in $\Phi_{T, p}^A : \Lambda^{p+2} A^* \otimes B^* \otimes C^* \to \Lambda^p A^* \otimes B \otimes C$, yielding an exact factorization $\Phi_{T, p}^A(M_n) = \mathrm{Id}_{W^*} \otimes \mathrm{Id}_W \otimes \Psi_{T, p}(n)$.
   - Exact $\mathbb{Q}$ rank computation (`verify.py`, Suite 6) confirms $\mathrm{rank}\,\Phi_{T, 1}^A(M_2) = 4 \cdot 16 = 64$ ($\underline{R} \ge 7$) and, for $M_{\langle 3, 3, 3 \rangle}$, $\mathrm{rank}\,\Phi_{T, p}^A(M_3) = 729, 2916, 5994, 5994$ for $p = 1, 2, 3, 4$. Since $q(q - 1)\binom{7}{p} \ge \mathrm{rank}$ gives $q \ge 11, 13, 14, 14$, higher tangency flattenings on $M_{\langle 3, 3, 3 \rangle}$ cap at $\underline{R}_{\mathbb{C}} \ge 14$.
4. **Full-$\mathfrak{sl}_m$ hook barrier for $M_{\langle 4, n, n \rangle}$ under partial $(202)$:**
   - Exact $\mathbb{Q}$ computation of the $2 \times 2$ block kernels for $m = 4$ (`verify.py`, Suite 6) gives $K_{22}(0,0,0,0) = 2$, $K_{22}(1,0,0,0) = 48$ ($L - m = 31$), and $K_{22}(1,1,0,0) = 288$ ($Q_r = Q_c = 194$). On a symmetric full-$\mathfrak{sl}_4$ hook of arm $a = \alpha n$ ($d = 30 \alpha n$), partial $(202)$ passes whenever $194 \alpha^2 + 62 \alpha \ge 8$, i.e., $d / n \ge \frac{15(\sqrt{2513} - 31)}{97} \approx 2.95822 < 3$. Hence partial $(202)$ on $F_{101}$ cannot beat Landsberg-Ottaviani $n^2 + 3 n$ for $m = 4$ (and for $m = 3$, the symmetric hook passes at $2.3474\, n$ while the asymmetric hook passes at our exact Theorem 1 constant $c^* = 2.32765\, n$).

---

## 5. Reproducibility

Run the standalone exact-arithmetic verifier (Python 3 standard library only, zero floating-point arithmetic):

```sh
bash replay.sh
```

This checks `SHA256SUMS`, executes `python3 -B verify.py` (all 6 exact-arithmetic suites, 0 floating-point operations), and confirms `BYTE_IDENTICAL` match against `verified.json`.
