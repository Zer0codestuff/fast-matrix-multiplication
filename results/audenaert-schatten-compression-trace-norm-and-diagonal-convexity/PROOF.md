# Partial Resolution of OpenProblemsInNLA MI-01 (Audenaert's Two-Row Schatten Norm-Compression Conjecture)

## 1. Problem Statement and Prior Status

Let $N, r_1, r_2, c_1, \dots, c_N$ be positive integers, and let $A_j \in \mathbb{C}^{r_1 \times c_j}$ and $B_j \in \mathbb{C}^{r_2 \times c_j}$ for $j = 1, \dots, N$. For $1 \le p < \infty$, let $\|X\|_p = (\sum_i \sigma_i(X)^p)^{1/p}$ denote the Schatten $p$-norm, and let $\|X\|_\infty = \sigma_1(X)$ denote the operator norm. Define the $2 \times N$ block matrix and its Schatten $p$-norm compression by
$$T = \begin{pmatrix} A_1 & \cdots & A_N \\ B_1 & \cdots & B_N \end{pmatrix}, \qquad C_p(T) = \begin{pmatrix} \|A_1\|_p & \cdots & \|A_N\|_p \\ \|B_1\|_p & \cdots & \|B_N\|_p \end{pmatrix}.$$

**Conjecture (Audenaert 2007/2008 [arXiv:math/0702186, LAA 428]; Zhang 2026 [arXiv:2410.21961v4, Conj. 1.14]; OpenProblemsInNLA MI-01):**
For every such partition,
$$\|T\|_p \ge \|C_p(T)\|_p \quad (1 \le p \le 2), \qquad \|T\|_p \le \|C_p(T)\|_p \quad (2 \le p < \infty). \tag{MI-01}$$

**Previously known cases:**
- $p = 2$ (exact Frobenius equality) and $p = \infty$ (trivial for all $m \times n$ block partitions).
- $p \ge 4$ for general $2 \times N$ partitions (Audenaert 2008, via King's $2 \times 2$ PSD inequality applied to $T T^*$ at $q = p/2 \ge 2$).
- $N = 1$, rank-$1$ blocks, rank-$1$ compression $C_p(T)$, and proportional rows $A_j = \alpha_j X, B_j = \beta_j Y$ (Audenaert 2008).
- $N = 2$ with $T \ge 0$ (King 2003, CMP 242).
- $N = 2$ with diagonal blocks (King and Nathanson 2004, LAA 389).
- $N = 2$ with $A_1 = B_2 = A$, $A_2 = B_1 = B$, i.e., matrix Hanner's inequality (Ball, Carlen, and Lieb 1994 for $1 \le p \le 4/3$ and $p \ge 4$; Heinavaara 2023/2025 [arXiv:2310.03227] for all $1 \le p < \infty$).
- Three-row ($3 \times 3$) and $0 < p < 1$ extensions are known to be false (Audenaert 2008).

**Previously open barriers:**
1. The entire range $1 \le p < 2$ for general noncommuting $2 \times N$ blocks (including the trace-norm endpoint $p = 1$, where Audenaert Section 2.2 and Section 4.4 Remark 2 noted that converse duality fails due to negative entries in the optimal dual $2 \times N$ matrix).
2. The range $2 < p < 4$ for general $2 \times N$ blocks.
3. Even for diagonal blocks with $N \ge 3$, convexity/concavity of $g_p(B) = \|B^{\circ 1/p}\|_p^p$ on $M_{2,N}(\mathbb{R}_{\ge 0})$ was left explicitly open by Audenaert (2008, Section 5).

---

## 2. Main Results Proved in This Document

We do **not** claim a full resolution of arbitrary noncommuting $2 \times N$ blocks in the open interior ranges $1 < p < 2$ and $2 < p < 4$. Instead, we establish four complete, rigorous theorems that settle two longstanding open subproblems of MI-01 in full generality, extend matrix Hanner's inequality to an arbitrary-width $2 \times N$ noncommuting family, and resolve Audenaert's duality obstruction into an exact minimax characterization:

1. **Theorem 1 (Trace-Norm Endpoint $p = 1$, Arbitrary Noncommuting $2 \times N$ Blocks):**
   For every $N \ge 1$, every $r_1, r_2, c_1, \dots, c_N \ge 1$, and all $A_j \in \mathbb{C}^{r_1 \times c_j}$, $B_j \in \mathbb{C}^{r_2 \times c_j}$,
   $$\|T\|_1 \ge \|C_1(T)\|_1.$$
   The proof constructs an explicit closed-form dual contraction $W$ ($\|W\|_\infty \le 1$, $\mathrm{Re}\,\mathrm{Tr}(W^* T) \ge \|C_1(T)\|_1$) whose off-diagonal block in $W W^*$ cancels identically.

2. **Theorem 2 (Audenaert's $M_{2,N}(\mathbb{R}_{\ge 0})$ Convexity/Concavity Conjecture and All $2 \times N$ Simultaneously Diagonalizable Blocks, All $N \ge 1$, All $1 \le p < \infty$):**
   For every integer $N \ge 1$, the map $g_p(B) = \|B^{\circ 1/p}\|_p^p$ on $M_{2,N}(\mathbb{R}_{\ge 0})$ is convex for $1 \le p \le 2$ and concave for $2 \le p < \infty$.
   Consequently, (MI-01) holds for **all** $N \ge 1$ and **all** $1 \le p < \infty$ whenever $T$ is unitarily simultaneously diagonalizable (there exist unitaries $U_1 \in U(r_1)$, $U_2 \in U(r_2)$, $V_j \in U(c_j)$ such that $U_1^* A_j V_j$ and $U_2^* B_j V_j$ are all diagonal; in particular, all diagonal-block matrices and all commuting normal-block matrices).
   The proof is a direct Hessian Schur-complement argument powered by an exact rank-$1$ matrix identity, matrix Cauchy-Schwarz, exact eigenbasis-angle cancellation, and the elementary hyperbolic inequality $\sinh(B u)/B \ge \sinh(A u)/A$. It also dramatically simplifies the $N = 2$ King-Nathanson theorem.

3. **Theorem 3 (Noncommutative Two-Operator $2 \times N$ Family Generalizing Matrix Hanner, All $N \ge 1$, All $1 \le p < \infty$):**
   Let $X, Y \in \mathbb{C}^{r \times c}$ be arbitrary (not necessarily commuting) complex matrices, and let $M_1, M_2 \in M_{2,N}(\mathbb{R})$ be simultaneously SVD-diagonalizable ($M_1 = U \Sigma_1 V^T$, $M_2 = U \Sigma_2 V^T$ with $U \in O(2)$ and $V \in \mathbb{R}^{N \times 2}$, $V^T V = I_2$). Then $T = M_1 \otimes X + M_2 \otimes Y$ satisfies (MI-01) for all $1 \le p < \infty$. (Taking $N = 2$, $M_1 = I_2$, $M_2 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ recovers Heinavaara's matrix Hanner inequality.)

4. **Theorem 4 (Signed Dual-Lifting Equivalence for $1 \le p \le 2$):**
   Using Sion's minimax theorem, we prove that (MI-01) at any fixed $p \in [1, 2]$ is equivalent to a signed block-matrix norm-completion problem at the conjugate exponent $q = p' \in [2, \infty]$. This explains precisely why Audenaert's Section 2.2 naive dual lifting failed, why Theorem 1 succeeds at $p = 1$, and what remains open for $1 < p < 2$.

We also report an exact diagnostic audit of the $p = 2$ derivative inequality $f'(2) \le 0$ and the exact failure modes of several tempting intermediate conjectures (Section 7).

---

## 3. Proof of Theorem 1 (The $p = 1$ Endpoint for Arbitrary $2 \times N$ Block Matrices)

### Lemma 3.1 (Sign Structure of $2 \times N$ Polar Powers)
Let $C = \begin{pmatrix} a_1 & \dots & a_N \\ b_1 & \dots & b_N \end{pmatrix} \in M_{2,N}(\mathbb{R}_{\ge 0})$ have $\mathrm{rank}(C) = 2$, and let $r < 0$. Then $H := (C C^T)^r \in M_2(\mathbb{R})$ is symmetric positive definite with entries
$$H = \begin{pmatrix} h_{11} & -h_{12} \\ -h_{12} & h_{22} \end{pmatrix}, \qquad h_{11} > 0, \quad h_{22} > 0, \quad h_{12} \ge 0, \quad \det(H) = h_{11} h_{22} - h_{12}^2 > 0.$$
Moreover, writing $U := H C = \begin{pmatrix} u_1 & \dots & u_N \\ v_1 & \dots & v_N \end{pmatrix}$, no column $j \in \{1, \dots, N\}$ can satisfy either $(u_j < 0, v_j \le 0)$ or $(u_j \le 0, v_j < 0)$.

**Proof.**
Since $\mathrm{rank}(C) = 2$, the $2 \times 2$ matrix $M := C C^T = \begin{pmatrix} \sum a_j^2 & \sum a_j b_j \\ \sum a_j b_j & \sum b_j^2 \end{pmatrix}$ is positive definite with $M_{12} \ge 0$. Write its spectral decomposition $M = \lambda_1 P_1 + \lambda_2 P_2$ with $\lambda_1 \ge \lambda_2 > 0$, where $P_1 = \begin{pmatrix} t & s \\ s & 1-t \end{pmatrix}$ and $P_2 = I_2 - P_1$ for some $t \in [0, 1]$ and $s = \sqrt{t(1-t)} \ge 0$ (choosing the top eigenvector in the first quadrant, which is possible since $M_{12} \ge 0$). Then $H = \lambda_1^r P_1 + \lambda_2^r P_2$ is positive definite (so $h_{11} > 0$, $h_{22} > 0$, $\det(H) = (\lambda_1 \lambda_2)^r > 0$), and its off-diagonal entry is
$$H_{12} = s (\lambda_1^r - \lambda_2^r) \le 0$$
because $s \ge 0$, $\lambda_1 \ge \lambda_2 > 0$, and $r < 0$. Thus $h_{12} := -H_{12} \ge 0$.

Now suppose for contradiction that $u_j < 0$ and $v_j \le 0$ for some $j$. Then
$$h_{11} a_j < h_{12} b_j \qquad \text{and} \qquad h_{22} b_j \le h_{12} a_j.$$
Since $h_{11}, h_{22} > 0$ and $a_j, b_j \ge 0$, the strict inequality $0 \le h_{11} a_j < h_{12} b_j$ forces $h_{12} > 0$ and $b_j > 0$. Then the second inequality gives $0 < h_{22} b_j \le h_{12} a_j$, forcing $a_j > 0$. Multiplying the two inequalities yields $h_{11} h_{22} a_j b_j < h_{12}^2 a_j b_j$, so $h_{11} h_{22} < h_{12}^2$, contradicting $\det(H) > 0$. By symmetry, $(u_j \le 0, v_j < 0)$ is likewise impossible. $\square$

### Proof of Theorem 1
Let $d := \max(r_1, r_2, c_1, \dots, c_N)$. Padding each row-block to $d$ rows and each column-block $j$ to $d$ columns with zeros produces a $2d \times N d$ matrix $\tilde{T}$ with square $d \times d$ blocks $\tilde{A}_j, \tilde{B}_j$ having the exact same nonzero singular values as $T, A_j, B_j$, respectively. Hence $\|\tilde{T}\|_1 = \|T\|_1$ and $C_1(\tilde{T}) = C_1(T)$, so we may assume without loss of generality that $A_j, B_j \in \mathbb{C}^{d \times d}$ for all $j = 1, \dots, N$.

Let $a_j := \|A_j\|_1$, $b_j := \|B_j\|_1$, and $C := C_1(T) = \begin{pmatrix} a_1 & \dots & a_N \\ b_1 & \dots & b_N \end{pmatrix}$. For each $j$, since $A_j, B_j$ are square $d \times d$ matrices, their singular value decompositions $A_j = P_j \Sigma_j Q_j^*$ and $B_j = \tilde{P}_j \tilde{\Sigma}_j \tilde{Q}_j^*$ provide exact unitaries $\hat{G}_j := P_j Q_j^* \in U(d)$ and $\hat{H}_j := \tilde{P}_j \tilde{Q}_j^* \in U(d)$ satisfying
$$\hat{G}_j \hat{G}_j^* = \hat{G}_j^* \hat{G}_j = I_d, \qquad \hat{H}_j \hat{H}_j^* = \hat{H}_j^* \hat{H}_j = I_d, \qquad \mathrm{Tr}(\hat{G}_j^* A_j) = a_j, \qquad \mathrm{Tr}(\hat{H}_j^* B_j) = b_j.$$

We split by $\mathrm{rank}(C) \in \{0, 1, 2\}$.

**Case 1: $\mathrm{rank}(C) = 0$.** Then $C = 0$ and $\|T\|_1 \ge 0 = \|C\|_1$ is trivial.

**Case 2: $\mathrm{rank}(C) = 1$.** Write $C = \sigma_1 x y^T$ with $\sigma_1 = \|C\|_1 > 0$ and unit vectors $x = (x_1, x_2)^T \in \mathbb{R}_{\ge 0}^2$, $y = (y_1, \dots, y_N)^T \in \mathbb{R}_{\ge 0}^N$. Set $X_j := x_1 y_j \hat{G}_j$, $Y_j := x_2 y_j \hat{H}_j$, and $W := \begin{pmatrix} X_1 & \dots & X_N \\ Y_1 & \dots & Y_N \end{pmatrix}$. Then
$$W W^* = \begin{pmatrix} x_1^2 I_d & x_1 x_2 Z \\ x_1 x_2 Z^* & x_2^2 I_d \end{pmatrix}, \qquad Z := \sum_{j=1}^N y_j^2 \hat{G}_j \hat{H}_j^*.$$
By the triangle inequality, $\|Z\|_\infty \le \sum_{j=1}^N y_j^2 \|\hat{G}_j \hat{H}_j^*\|_\infty = 1$. For any vector $\begin{pmatrix} \xi \\ \eta \end{pmatrix} \in \mathbb{C}^{2d}$ with $\|\xi\|_2^2 + \|\eta\|_2^2 = 1$,
$$\left\langle \begin{pmatrix} \xi \\ \eta \end{pmatrix}, W W^* \begin{pmatrix} \xi \\ \eta \end{pmatrix} \right\rangle = x_1^2 \|\xi\|_2^2 + x_2^2 \|\eta\|_2^2 + 2 x_1 x_2 \mathrm{Re}\langle \xi, Z \eta \rangle \le (x_1 \|\xi\|_2 + x_2 \|\eta\|_2)^2 \le (x_1^2 + x_2^2)(\|\xi\|_2^2 + \|\eta\|_2^2) = 1.$$
Hence $\|W\|_\infty \le 1$, and by trace duality for the Schatten $1$-norm,
$$\|T\|_1 \ge \mathrm{Re}\,\mathrm{Tr}(W^* T) = \sum_{j=1}^N \big(x_1 y_j a_j + x_2 y_j b_j\big) = \mathrm{Tr}((x y^T)^T C) = \sigma_1 = \|C\|_1.$$

**Case 3: $\mathrm{rank}(C) = 2$.** Apply Lemma 3.1 with $r = -1/2$ to get $H = (C C^T)^{-1/2}$ and $U = H C = \begin{pmatrix} u_1 & \dots & u_N \\ v_1 & \dots & v_N \end{pmatrix}$. Then
$$U U^T = H (C C^T) H = I_2, \qquad \mathrm{Tr}(U^T C) = \mathrm{Tr}(H C C^T) = \mathrm{Tr}((C C^T)^{1/2}) = \|C\|_1.$$
In particular, $\sum_{j=1}^N u_j^2 = \sum_{j=1}^N v_j^2 = 1$ and $\sum_{j=1}^N u_j v_j = 0$.

By Lemma 3.1, the column index set $\{1, \dots, N\}$ is the disjoint union of
$$I_{++} := \{j : u_j \ge 0,\ v_j \ge 0\}, \qquad I_{+-} := \{j : u_j > 0,\ v_j < 0\}, \qquad I_{-+} := \{j : u_j < 0,\ v_j > 0\}.$$
Define
$$S_+ := \sum_{j \in I_{++}} u_j v_j \ge 0, \qquad S_- := \sum_{j \in I_{+-} \cup I_{-+}} (-u_j v_j) \ge 0.$$
Since $\sum_{j=1}^N u_j v_j = S_+ - S_- = 0$, we have $S_+ = S_-$.

- *Subcase 3a: $S_+ = 0$.* Then $S_- = 0$. Because every term $-u_j v_j$ for $j \in I_{+-} \cup I_{-+}$ is strictly positive, we must have $I_{+-} = I_{-+} = \emptyset$, and $u_j v_j = 0$ for every $j \in I_{++}$. Setting $X_j := u_j \hat{G}_j$ and $Y_j := v_j \hat{H}_j$ yields $W W^* = \begin{pmatrix} (\sum u_j^2) I_d & 0 \\ 0 & (\sum v_j^2) I_d \end{pmatrix} = I_{2d}$, so $\|W\|_\infty = 1$ and $\|T\|_1 \ge \mathrm{Re}\,\mathrm{Tr}(W^* T) = \mathrm{Tr}(U^T C) = \|C\|_1$.

- *Subcase 3b: $S_+ > 0$.* Define the $d \times d$ matrix
  $$K := \frac{1}{S_+} \sum_{j \in I_{++}} (u_j v_j) \, \hat{G}_j \hat{H}_j^*.$$
  Since $u_j v_j \ge 0$ for all $j \in I_{++}$ and each $\hat{G}_j \hat{H}_j^*$ is unitary, the triangle inequality gives
  $$\|K\|_\infty \le \frac{1}{S_+} \sum_{j \in I_{++}} u_j v_j = 1,$$
  so $K K^* \le I_d$ and $K^* K \le I_d$. Now construct $W = \begin{pmatrix} X_1 & \dots & X_N \\ Y_1 & \dots & Y_N \end{pmatrix}$ by:
  $$\begin{aligned}
  X_j &= u_j \hat{G}_j, & Y_j &= v_j \hat{H}_j & &\text{for } j \in I_{++}, \\
  X_j &= u_j \hat{G}_j, & Y_j &= v_j K^* \hat{G}_j & &\text{for } j \in I_{+-}, \\
  X_j &= u_j K \hat{H}_j, & Y_j &= v_j \hat{H}_j & &\text{for } j \in I_{-+}.
  \end{aligned}$$
  We check the three blocks of $W W^*$:
  1. Off-diagonal $(1, 2)$ block:
     $$\sum_{j=1}^N X_j Y_j^* = \sum_{j \in I_{++}} (u_j v_j) \hat{G}_j \hat{H}_j^* + \sum_{j \in I_{+-}} (u_j v_j) \hat{G}_j \hat{G}_j^* K + \sum_{j \in I_{-+}} (u_j v_j) K \hat{H}_j \hat{H}_j^* = S_+ K - S_- K = 0.$$
  2. Diagonal $(1, 1)$ block:
     $$\sum_{j=1}^N X_j X_j^* = \left(\sum_{j \in I_{++} \cup I_{+-}} u_j^2\right) I_d + \left(\sum_{j \in I_{-+}} u_j^2\right) K K^* \le \left(\sum_{j=1}^N u_j^2\right) I_d = I_d.$$
  3. Diagonal $(2, 2)$ block:
     $$\sum_{j=1}^N Y_j Y_j^* = \left(\sum_{j \in I_{++} \cup I_{-+}} v_j^2\right) I_d + \left(\sum_{j \in I_{+-}} v_j^2\right) K^* K \le \left(\sum_{j=1}^N v_j^2\right) I_d = I_d.$$
  Therefore $W W^* \le I_{2d}$, i.e., $\|W\|_\infty \le 1$.

  Finally, we lower-bound each summand of $\mathrm{Re}\,\mathrm{Tr}(W^* T) = \sum_{j=1}^N \big(\mathrm{Re}\,\mathrm{Tr}(X_j^* A_j) + \mathrm{Re}\,\mathrm{Tr}(Y_j^* B_j)\big)$:
  - Whenever $u_j \ge 0$, $X_j = u_j \hat{G}_j$, so $\mathrm{Re}\,\mathrm{Tr}(X_j^* A_j) = u_j \mathrm{Tr}(\hat{G}_j^* A_j) = u_j a_j$.
  - Whenever $u_j < 0$ (i.e., $j \in I_{-+}$), $\|X_j\|_\infty = |u_j| \|K \hat{H}_j\|_\infty \le |u_j| = -u_j$, so by Schatten Holder duality,
    $$\mathrm{Re}\,\mathrm{Tr}(X_j^* A_j) \ge -\|X_j\|_\infty \|A_j\|_1 \ge u_j a_j.$$
  - Similarly, $\mathrm{Re}\,\mathrm{Tr}(Y_j^* B_j) = v_j b_j$ whenever $v_j \ge 0$, and $\mathrm{Re}\,\mathrm{Tr}(Y_j^* B_j) \ge -\|Y_j\|_\infty \|B_j\|_1 \ge v_j b_j$ whenever $v_j < 0$ (since $\|Y_j\|_\infty = |v_j| \|K^* \hat{G}_j\|_\infty \le -v_j$).

  Summing over $j = 1, \dots, N$ gives
  $$\|T\|_1 \ge \mathrm{Re}\,\mathrm{Tr}(W^* T) \ge \sum_{j=1}^N (u_j a_j + v_j b_j) = \mathrm{Tr}(U^T C) = \|C\|_1 = \|C_1(T)\|_1. \quad \square$$

---

## 4. Proof of Theorem 2 (Convexity/Concavity of $g_p$ on $M_{2,N}(\mathbb{R}_{\ge 0})$ and $2 \times N$ Simultaneously Diagonalizable Blocks)

Recall from Audenaert (2008, Section 5) that for $1 \le p < \infty$ and $B \in M_{2,N}(\mathbb{R}_{\ge 0})$,
$$g_p(B) := \|B^{\circ 1/p}\|_p^p = \mathrm{Tr}\!\left(\big(B^{\circ 1/p} (B^{\circ 1/p})^T\big)^{p/2}\right),$$
where $B^{\circ 1/p}$ denotes the entrywise $(1/p)$-th power. Notice $g_p$ is continuous on $M_{2,N}(\mathbb{R}_{\ge 0})$ and positively $1$-homogeneous: $g_p(\lambda B) = \lambda g_p(B)$ for all $\lambda \ge 0$.

### 4.1. Exact Hessian Formula and Schur Complement for $1 < p < 2$

Fix $1 < p < 2$ and put $q := p/2 \in (1/2, 1)$. For $N = 1$, $g_p(x, y) = (x^{2/p} + y^{2/p})^{p/2} = \|(x, y)\|_{2/p}$ is convex because $2/p \in (1, 2)$. Assume henceforth that $N \ge 2$.

Let $X \in M_{2,N}(\mathbb{R}_{>0})$ be any strictly positive matrix whose entrywise power $C := X^{\circ 1/p} = \begin{pmatrix} a_1 & \dots & a_N \\ b_1 & \dots & b_N \end{pmatrix}$ has $\mathrm{rank}(C) = 2$. Set
$$X_j := \begin{pmatrix} a_j^2 & a_j b_j \\ a_j b_j & b_j^2 \end{pmatrix}, \qquad M := C C^T = \sum_{j=1}^N X_j = \begin{pmatrix} \alpha_M & \gamma_M \\ \gamma_M & \beta_M \end{pmatrix} > 0.$$
Since $a_j, b_j > 0$, we have $\gamma_M = \sum_{j=1}^N a_j b_j > 0$, so $M$ has strictly distinct positive eigenvalues $\lambda_1 > \lambda_2 > 0$. Write $M = Q \mathrm{diag}(\lambda_1, \lambda_2) Q^T$ where $Q \in O(2)$ has its first column $(\cos\varphi, \sin\varphi)^T$ in the open first quadrant ($\varphi \in (0, \pi/2)$) and its second column $(-\sin\varphi, \cos\varphi)^T$. By Lemma 3.1 (with $r = q - 1 \in (-1/2, 0)$),
$$H := M^{q-1} = \begin{pmatrix} h_{11} & -k \\ -k & h_{22} \end{pmatrix} > 0,$$
with $h_{11} > 0$, $h_{22} > 0$, $k > 0$ (strict because $s = \cos\varphi \sin\varphi > 0$ and $\lambda_1 > \lambda_2$), and $\det(H) = h_{11} h_{22} - k^2 = (\lambda_1 \lambda_2)^{q-1} > 0$.

Now fix an arbitrary tangent matrix $Y \in M_{2,N}(\mathbb{R})$ and parameterize it by $V = \begin{pmatrix} u_1 & \dots & u_N \\ w_1 & \dots & w_N \end{pmatrix} \in M_{2,N}(\mathbb{R})$ via $Y_{1j} = p a_j^p u_j$ and $Y_{2j} = p b_j^p w_j$. Let $V_j := (u_j, w_j)^T$. Expanding $(1 + t p v)^{1/p} = 1 + t v + \frac{1}{2}(1-p) t^2 v^2 + O(t^3)$ yields
$$C(t) := (X + t Y)^{\circ 1/p} = C + t \dot{C} + \frac{t^2}{2} \ddot{C} + O(t^3),$$
with $\dot{C}_{1j} = a_j u_j$, $\dot{C}_{2j} = b_j w_j$, $\ddot{C}_{1j} = (1-p) a_j u_j^2$, $\ddot{C}_{2j} = (1-p) b_j w_j^2$. Therefore $M(t) := C(t) C(t)^T = M + t \dot{M} + \frac{t^2}{2} \ddot{M} + O(t^3)$, where
$$\dot{M} = \sum_{j=1}^N \begin{pmatrix} 2 a_j^2 u_j & a_j b_j (u_j + w_j) \\ a_j b_j (u_j + w_j) & 2 b_j^2 w_j \end{pmatrix},$$
$$\ddot{M} = \sum_{j=1}^N \begin{pmatrix} 2(2-p) a_j^2 u_j^2 & a_j b_j \big((1-p)(u_j^2 + w_j^2) + 2 u_j w_j\big) \\ a_j b_j \big((1-p)(u_j^2 + w_j^2) + 2 u_j w_j\big) & 2(2-p) b_j^2 w_j^2 \end{pmatrix}.$$

By the standard Daleckii-Krein second-derivative formula for $t \mapsto \mathrm{Tr}(M(t)^q)$ on positive definite matrices,
$$\left.\frac{d^2}{dt^2} g_p(X + t Y)\right|_{t=0} = q\,\mathrm{Tr}(H \ddot{M}) + q \sum_{r, s = 1}^2 \phi_{q-1}(\lambda_r, \lambda_s) \, \big|(Q^T \dot{M} Q)_{rs}\big|^2, \tag{4.1}$$
where $\phi_{q-1}(\lambda_r, \lambda_r) = (q-1)\lambda_r^{q-2} < 0$ and $\phi_{q-1}(\lambda_1, \lambda_2) = \frac{\lambda_1^{q-1} - \lambda_2^{q-1}}{\lambda_1 - \lambda_2} < 0$.

Equip the $3$-dimensional space $\mathrm{Sym}_2(\mathbb{R})$ of real symmetric $2 \times 2$ matrices with the Frobenius inner product $\langle S, T \rangle = \mathrm{Tr}(S T)$ and the orthonormal basis
$$E_1 = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad E_2 = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}, \qquad E_3 = \frac{1}{\sqrt{2}} \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix},$$
identifying $S = \begin{pmatrix} s_{11} & s_{12} \\ s_{12} & s_{22} \end{pmatrix}$ with $\mathrm{vec}(S) := (s_{11}, s_{22}, \sqrt{2} s_{12})^T \in \mathbb{R}^3$. Define the positive definite linear operator $\Lambda(M) : \mathrm{Sym}_2(\mathbb{R}) \to \mathrm{Sym}_2(\mathbb{R})$ by
$$\langle S, \Lambda(M) S \rangle := -\sum_{r, s = 1}^2 \phi_{q-1}(\lambda_r, \lambda_s) \, \big|(Q^T S Q)_{rs}\big|^2 > 0.$$
Define also the linear maps $L_j : \mathbb{R}^2 \to \mathrm{Sym}_2(\mathbb{R})$ by $L_j(u_j, w_j)^T := \begin{pmatrix} 2 a_j^2 u_j & a_j b_j (u_j + w_j) \\ a_j b_j (u_j + w_j) & 2 b_j^2 w_j \end{pmatrix}$, so $\dot{M} = \sum_{j=1}^N L_j V_j$. Direct expansion of $\mathrm{Tr}(H \ddot{M})$ gives
$$\mathrm{Tr}(H \ddot{M}) = \sum_{j=1}^N V_j^T (2 Q_j) V_j, \qquad Q_j := \begin{pmatrix} (2-p) h_{11} a_j^2 + (p-1) k a_j b_j & -k a_j b_j \\ -k a_j b_j & (2-p) h_{22} b_j^2 + (p-1) k a_j b_j \end{pmatrix}.$$

### Lemma 4.1 (Strict Positivity of $Q_j$ and $D(X_j)$)
For every $a, b > 0$, define the linear functional on $\mathrm{Sym}_2(\mathbb{R})$ by
$$D\!\begin{pmatrix} x & z \\ z & y \end{pmatrix} := (p-1) k (h_{11} x + h_{22} y) + \big((2-p) h_{11} h_{22} - p k^2\big) z.$$
Then for every $X_j = \begin{pmatrix} a_j^2 & a_j b_j \\ a_j b_j & b_j^2 \end{pmatrix}$ with $a_j, b_j > 0$, we have $D(X_j) > 0$, $\det(Q_j) = (2-p) a_j b_j D(X_j) > 0$, and $Q_j > 0$.

**Proof.**
By direct expansion,
$$\begin{aligned}
\det(Q_j) &= \big((2-p) h_{11} a_j^2 + (p-1) k a_j b_j\big)\big((2-p) h_{22} b_j^2 + (p-1) k a_j b_j\big) - k^2 a_j^2 b_j^2 \\
&= (2-p)^2 h_{11} h_{22} a_j^2 b_j^2 + (2-p)(p-1) k a_j b_j (h_{11} a_j^2 + h_{22} b_j^2) + ((p-1)^2 - 1) k^2 a_j^2 b_j^2 \\
&= (2-p) a_j b_j \Big[ (p-1) k (h_{11} a_j^2 + h_{22} b_j^2) + \big((2-p) h_{11} h_{22} - p k^2\big) a_j b_j \Big] = (2-p) a_j b_j D(X_j),
\end{aligned}$$
using $(p-1)^2 - 1 = p(p-2) = -p(2-p)$. Since $h_{11}, h_{22} > 0$, $a_j, b_j > 0$, AM-GM gives $h_{11} a_j^2 + h_{22} b_j^2 \ge 2 \sqrt{h_{11} h_{22}}\, a_j b_j$. Because $h_{11} h_{22} > k^2 > 0$, $p - 1 > 0$, and $2 - p > 0$, we obtain
$$D(X_j) \ge \Big( 2(p-1) k \sqrt{h_{11} h_{22}} + (2-p) h_{11} h_{22} - p k^2 \Big) a_j b_j > \big(2(p-1) + (2-p) - p\big) k^2 a_j b_j = 0.$$
Since $(Q_j)_{11} = (2-p) h_{11} a_j^2 + (p-1) k a_j b_j > 0$ and $\det(Q_j) > 0$, Sylvester's criterion yields $Q_j > 0$. $\square$

By Lemma 4.1, the block-diagonal operator $\mathcal{D} := \bigoplus_{j=1}^N (2 Q_j)$ on $\mathbb{R}^{2N}$ is strictly positive definite. Let $L : \mathbb{R}^{2N} \to \mathrm{Sym}_2(\mathbb{R})$ be $L V = \sum_{j=1}^N L_j V_j$. By (4.1) and the Schur complement characterization of $\mathcal{D} - L^T \Lambda(M) L \succeq 0$ (equivalently, $\Lambda(M)^{-1} - L \mathcal{D}^{-1} L^T \succeq 0$), the Hessian $D^2 g_p(X)$ is positive semidefinite if and only if
$$\sum_{j=1}^N \Psi(X_j) \;\preceq\; \Lambda(M)^{-1} \qquad \text{on } \mathrm{Sym}_2(\mathbb{R}), \tag{4.2}$$
where $\Psi(X_j) := L_j (2 Q_j)^{-1} L_j^T$.

### Lemma 4.2 (Exact Rank-$1$ Operator Decomposition)
For any $X = \begin{pmatrix} x & z \\ z & y \end{pmatrix} \in \mathrm{Sym}_2(\mathbb{R})$, define the linear symmetric operator $\mathcal{L}_1(X)$ on $\mathrm{Sym}_2(\mathbb{R})$ and the linear vector $w(X) \in \mathbb{R}^3$ (in the $(E_1, E_2, E_3)$ basis) by
$$\mathcal{L}_1(X)[S] := \frac{1}{2-p} \big(H^{-1} S X + X S H^{-1}\big), \qquad w(X) := \begin{pmatrix} \sqrt{2}(k x - h_{22} z) \\ \sqrt{2}(h_{11} z - k y) \\ h_{11} x - h_{22} y \end{pmatrix}.$$
Then for every rank-$1$ positive matrix $X = \begin{pmatrix} a^2 & ab \\ ab & b^2 \end{pmatrix}$ with $a, b > 0$, the exact algebraic identity
$$\mathcal{L}_1(X) - \Psi(X) = \frac{k(p-1)}{(2-p) \det(H) \, D(X)} \, w(X) w(X)^T \tag{4.3}$$
holds in the $(E_1, E_2, E_3)$ basis.

**Proof.**
Set $x = a^2$, $y = b^2$, $z = a b$ (so $x y = z^2$) and $\delta := \det(H) = h_{11} h_{22} - k^2$. Write $A := \delta H^{-1} = \begin{pmatrix} h_{22} & k \\ k & h_{11} \end{pmatrix}$. Since $A, X, E_i, E_j$ are symmetric, $\mathrm{Tr}\big(E_i (A E_j X + X E_j A)\big) = 2\,\mathrm{Tr}(E_i A E_j X)$, which yields the exact $3 \times 3$ matrix of $(2-p)\delta\,\mathcal{L}_1(X)$ in the orthonormal basis $(E_1, E_2, E_3)$:
$$(2-p)\delta \, \mathcal{L}_1(X) = \begin{pmatrix} 2 h_{22} x & 2 k z & \sqrt{2}(k x + h_{22} z) \\ 2 k z & 2 h_{11} y & \sqrt{2}(h_{11} z + k y) \\ \sqrt{2}(k x + h_{22} z) & \sqrt{2}(h_{11} z + k y) & h_{11} x + h_{22} y + 2 k z \end{pmatrix}.$$
Meanwhile, by Lemma 4.1, $(2 Q)^{-1} = \frac{1}{2(2-p) z D(X)} \begin{pmatrix} (2-p) h_{22} y + (p-1) k z & k z \\ k z & (2-p) h_{11} x + (p-1) k z \end{pmatrix}$, and $L = \begin{pmatrix} 2 x & 0 \\ 0 & 2 y \\ \sqrt{2} z & \sqrt{2} z \end{pmatrix}$. Multiplying $L (2 Q)^{-1} L^T$ and cancelling $z = a b$ using $x y = z^2$ gives
$$(2-p) D(X) \, \Psi(X) = \begin{pmatrix} 2 x \big((p-1) k x + (2-p) h_{22} z\big) & 2 k z^2 & \sqrt{2} z \big(p k x + (2-p) h_{22} z\big) \\ 2 k z^2 & 2 y \big((2-p) h_{11} z + (p-1) k y\big) & \sqrt{2} z \big((2-p) h_{11} z + p k y\big) \\ \sqrt{2} z \big(p k x + (2-p) h_{22} z\big) & \sqrt{2} z \big((2-p) h_{11} z + p k y\big) & z \big((2-p)(h_{11} x + h_{22} y) + 2 p k z\big) \end{pmatrix}.$$
Multiplying $\mathcal{L}_1(X) - \Psi(X)$ by $(2-p) \delta D(X)$ and substituting $x = a^2$, $y = b^2$, $z = ab$, and $\delta = h_{11} h_{22} - k^2$, each of the six independent entries factors cleanly:
- $(1, 1)$: $2 h_{22} a^2 D - 2 \delta a^2 \big((p-1) k a^2 + (2-p) h_{22} ab\big) = 2 a^2 k (p-1) (a k - b h_{22})^2 = k(p-1) w_1(X)^2$.
- $(1, 2)$: $2 k a b D - 2 \delta k a^2 b^2 = 2 a b k (p-1) (a h_{11} - b k)(a k - b h_{22}) = k(p-1) w_1(X) w_2(X)$.
- $(1, 3)$: $\sqrt{2}(h_{22} ab + k a^2) D - \sqrt{2} \delta ab \big(p k a^2 + (2-p) h_{22} ab\big) = \sqrt{2} a k (p-1) (a k - b h_{22})(a^2 h_{11} - b^2 h_{22}) = k(p-1) w_1(X) w_3(X)$.
- $(2, 2)$: $2 h_{11} b^2 D - 2 \delta b^2 \big((2-p) h_{11} ab + (p-1) k b^2\big) = 2 b^2 k (p-1) (a h_{11} - b k)^2 = k(p-1) w_2(X)^2$.
- $(2, 3)$: $\sqrt{2}(k b^2 + h_{11} ab) D - \sqrt{2} \delta ab \big((2-p) h_{11} ab + p k b^2\big) = \sqrt{2} b k (p-1) (a h_{11} - b k)(a^2 h_{11} - b^2 h_{22}) = k(p-1) w_2(X) w_3(X)$.
- $(3, 3)$: $(h_{11} a^2 + h_{22} b^2 + 2 k ab) D - \delta ab \big((2-p)(h_{11} a^2 + h_{22} b^2) + 2 p k ab\big) = k(p-1)(a^2 h_{11} - b^2 h_{22})^2 = k(p-1) w_3(X)^2$.

All six polynomial identities hold identically in $\mathbb{Z}[p, a, b, h_{11}, h_{22}, k]$ (and are symbolically certified in exact integer polynomial arithmetic by `verify.py`). $\square$

### Lemma 4.3 (Matrix Cauchy-Schwarz and Exact Eigenbasis Cancellation)
Under the assumptions of Section 4.1,
$$\sum_{j=1}^N \Psi(X_j) \;\preceq\; \mathcal{L}_1(M) - \frac{k(p-1)}{(2-p) \det(H)} \frac{w(M) w(M)^T}{D(M)} \;\preceq\; \Lambda(M)^{-1}. \tag{4.4}$$

**Proof.**
*First inequality.* Summing (4.3) over $j = 1, \dots, N$ and using linearity of $\mathcal{L}_1$, $w$, and $D$ together with $M = \sum_{j=1}^N X_j$ gives
$$\mathcal{L}_1(M) - \sum_{j=1}^N \Psi(X_j) = \frac{k(p-1)}{(2-p)\det(H)} \sum_{j=1}^N \frac{w(X_j) w(X_j)^T}{D(X_j)}.$$
Since $D(X_j) > 0$ (Lemma 4.1) and $k(p-1) / ((2-p)\det(H)) > 0$, the Cauchy-Schwarz inequality for any $\xi \in \mathbb{R}^3$ yields
$$\left( \sum_{j=1}^N \xi^T w(X_j) \right)^2 = \left( \sum_{j=1}^N \frac{\xi^T w(X_j)}{\sqrt{D(X_j)}} \sqrt{D(X_j)} \right)^2 \le \left( \sum_{j=1}^N \frac{(\xi^T w(X_j))^2}{D(X_j)} \right) \left( \sum_{j=1}^N D(X_j) \right),$$
which is precisely $\sum_{j=1}^N \frac{w(X_j) w(X_j)^T}{D(X_j)} \succeq \frac{w(M) w(M)^T}{D(M)}$. This proves the first inequality in (4.4).

*Second inequality.* By homogeneity of $M$ (multiplying $M$ by $\lambda_2^{-1}$ scales all terms by $\lambda_2^{2-q}$), we may assume $\lambda_2 = 1$ and $\lambda_1 = r > 1$. Write $t := \cos^2\varphi \in (0, 1)$ and $s := \cos\varphi \sin\varphi = \sqrt{t(1-t)} > 0$, so the spectral projectors of $M$ are
$$P_1 = \begin{pmatrix} t & s \\ s & 1-t \end{pmatrix}, \qquad P_2 = \begin{pmatrix} 1-t & -s \\ -s & t \end{pmatrix}.$$
Thus $M = r P_1 + P_2$ and $H = M^{q-1} = r^{q-1} P_1 + P_2$, giving
$$\alpha_M = r t + (1-t), \quad \beta_M = r(1-t) + t, \quad \gamma_M = (r-1) s,$$
$$h_{11} = r^{q-1} t + (1-t), \quad h_{22} = r^{q-1}(1-t) + t, \quad k = (1 - r^{q-1}) s, \quad \det(H) = r^{q-1}.$$

Consider the orthonormal basis of $\mathrm{Sym}_2(\mathbb{R})$ aligned with the eigenbasis $Q$ of $M$:
$$F_1 := P_1, \qquad F_2 := P_2, \qquad F_3 := Q \frac{1}{\sqrt{2}} \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} Q^T = \frac{1}{\sqrt{2}} \begin{pmatrix} -2 s & 2t - 1 \\ 2t - 1 & 2 s \end{pmatrix}.$$
In this basis, BOTH $\Lambda(M)^{-1}$ and $\mathcal{L}_1(M)$ are diagonal:
- $\Lambda(M)^{-1}$ has eigenvalues $-\phi_{q-1}(r, r)^{-1} = \frac{2}{2-p} r^{2-q}$ on $F_1$, $-\phi_{q-1}(1, 1)^{-1} = \frac{2}{2-p}$ on $F_2$, and $-\phi_{q-1}(r, 1)^{-1} = \frac{r - 1}{1 - r^{q-1}}$ on $F_3$.
- Since $H^{-1} = r^{1-q} P_1 + P_2$ and $M = r P_1 + P_2$, $\mathcal{L}_1(M)[S] = \frac{1}{2-p}(H^{-1} S M + M S H^{-1})$ has eigenvalues $\frac{2}{2-p} r^{2-q}$ on $F_1$, $\frac{2}{2-p}$ on $F_2$, and $\frac{1}{2-p}(r^{1-q} + r)$ on $F_3$.

Hence $\mathcal{L}_1(M) - \Lambda(M)^{-1}$ is rank-$1$ along $F_3$:
$$\mathcal{L}_1(M) - \Lambda(M)^{-1} = \mathrm{ev}_{\mathrm{need}} \, \mathrm{vec}(F_3) \mathrm{vec}(F_3)^T, \qquad \mathrm{ev}_{\mathrm{need}} := \frac{r + r^{1-q}}{2 - p} - \frac{r - 1}{1 - r^{q-1}}. \tag{4.5}$$

Now evaluate $w(M)$ and $D(M)$ directly:
- $k \alpha_M - h_{22} \gamma_M = s \big((1 - r^{q-1})(r t + 1 - t) - (r^{q-1}(1-t) + t)(r - 1)\big) = -s (r^q - 1)$,
- $h_{11} \gamma_M - k \beta_M = s (r^q - 1)$,
- $h_{11} \alpha_M - h_{22} \beta_M = (r^q - 1)(2t - 1)$.

Comparing with $\mathrm{vec}(F_3) = (-\sqrt{2} s, \sqrt{2} s, 2t - 1)^T$, we obtain the exact eigenvector alignment:
$$w(M) = (r^q - 1) \, \mathrm{vec}(F_3), \qquad \|w(M)\|_2^2 = (r^q - 1)^2. \tag{4.6}$$
Next, expanding $D(M) = (p-1) k (h_{11} \alpha_M + h_{22} \beta_M) + ((2-p) h_{11} h_{22} - p k^2) \gamma_M$ using $s^2 = t(1-t)$ shows that all $t$-dependence cancels identically:
$$D(M) = s \Big( r^{q-1}(r - 1) - (p-1)(r^{p-1} - 1) \Big). \tag{4.7}$$
(Indeed, $h_{11} \alpha_M + h_{22} \beta_M = \mathrm{Tr}(H M) + 2 k \gamma_M = (r^q + 1) + 2 s^2 (1 - r^{q-1})(r - 1)$, while $h_{11} h_{22} = r^{q-1} + s^2 (1 - r^{q-1})^2$ and $k^2 = s^2 (1 - r^{q-1})^2$; thus the coefficient of $s^3 (1 - r^{q-1})^2 (r - 1)$ in $D(M)$ is $2(p-1) + (2-p) - p = 0$ identically, leaving $D(M)/s = (p-1)(1 - r^{q-1})(r^q + 1) + (2-p) r^{q-1}(r - 1) = r^{q-1}(r - 1) - (p-1)(r^{p-1} - 1)$.)

Since $w(M)$ is parallel to $\mathrm{vec}(F_3)$ and $k / s = 1 - r^{q-1}$ is also independent of $t$, the second inequality of (4.4) reduces to the pure scalar inequality $\mathrm{ev}_{\mathrm{CS}} \ge \mathrm{ev}_{\mathrm{need}}$, where
$$\mathrm{ev}_{\mathrm{CS}} := \frac{k(p-1) \|w(M)\|_2^2}{(2-p) \det(H) D(M)} = \frac{(p-1)(1 - r^{q-1})(r^q - 1)^2}{(2-p) r^{q-1} \big(r^{q-1}(r-1) - (p-1)(r^{p-1}-1)\big)}.$$
Note that $D(M) = \sum_{j=1}^N D(X_j) > 0$, so the denominator is strictly positive.

Set $r = e^{2u}$ with $u > 0$, and put $A := 1 - q = \frac{2-p}{2} \in (0, 1/2)$ and $B := q = \frac{p}{2} \in (1/2, 1)$. Notice that $A + B = 1$ and $B - A = p - 1 \in (0, 1)$. Rewriting every factor in hyperbolic functions:
- $1 - r^{q-1} = 1 - e^{-2 A u} = 2 e^{-A u} \sinh(A u)$,
- $r^q - 1 = e^{2 B u} - 1 = 2 e^{B u} \sinh(B u)$,
- $r^{q-1}(r - 1) - (p-1)(r^{p-1} - 1) = 2 e^{(2B - 1)u} \big(\sinh(u) - (B - A)\sinh((B - A) u)\big)$,
- $r + r^{1-q} = e^{2u} + e^{2 A u} = 2 e^{(1 + A) u} \cosh(B u)$,
- $(r - 1)/(1 - r^{q-1}) = e^{(1 + A) u} \sinh(u) / \sinh(A u)$.

The common positive factor $e^{(1 + A) u}$ cancels from both $\mathrm{ev}_{\mathrm{CS}}$ and $\mathrm{ev}_{\mathrm{need}}$:
$$e^{-(1+A)u} \, \mathrm{ev}_{\mathrm{CS}} = \frac{2(B - A) \sinh(A u) \sinh^2(B u)}{A \big(\sinh(u) - (B - A)\sinh((B - A) u)\big)}, \qquad e^{-(1+A)u} \, \mathrm{ev}_{\mathrm{need}} = \frac{\cosh(B u)}{A} - \frac{\sinh(u)}{\sinh(A u)}.$$
Multiplying $e^{-(1+A)u}(\mathrm{ev}_{\mathrm{CS}} - \mathrm{ev}_{\mathrm{need}})$ by the strictly positive denominator $A \sinh(A u) \big(\sinh(u) - (B - A)\sinh((B - A)u)\big)$ yields
$$\Delta(u, A) := 2(B - A) \sinh^2(A u) \sinh^2(B u) - \big(\sinh(A u) \cosh(B u) - A \sinh(u)\big)\big(\sinh(u) - (B - A)\sinh((B - A) u)\big).$$
Using $B = 1 - A$ and elementary product-to-sum identities (or expanding in exponentials $e^{\pm 2Au}, e^{\pm 2Bu}, e^{\pm 2u}$), all terms with exponents $\pm 2u$, $\pm 2(1-2A)u$, and $\pm (2-4A)u$ cancel identically, leaving:
$$\Delta(u, A) = A^2 \cosh(2 B u) - B^2 \cosh(2 A u) + (B - A) = 2 \Big( A^2 \sinh^2(B u) - B^2 \sinh^2(A u) \Big)$$
(since $A^2 - B^2 + B - A = (A - B)(A + B - 1) = 0$ and $\cosh(2x) - 1 = 2 \sinh^2(x)$). Therefore,
$$\Delta(u, A) = 2 A^2 B^2 \left[ \left(\frac{\sinh(B u)}{B}\right)^2 - \left(\frac{\sinh(A u)}{A}\right)^2 \right] > 0,$$
because $u > 0$, $B > A > 0$, and $t \mapsto \frac{\sinh(t u)}{t} = \sum_{n=0}^\infty \frac{u^{2n+1}}{(2n+1)!} t^{2n}$ is strictly increasing on $(0, \infty)$. Thus $\mathrm{ev}_{\mathrm{CS}} > \mathrm{ev}_{\mathrm{need}}$, establishing (4.4) and hence $D^2 g_p(X) \succeq 0$. $\square$

### 4.2. Completing the Proof of Theorem 2

**Step 1: Global convexity of $g_p$ on $M_{2,N}(\mathbb{R}_{\ge 0})$ for $1 \le p \le 2$.**
The cases $p = 1$ ($g_1(B) = \|B\|_1$) and $p = 2$ ($g_2(B) = \sum_{i,j} B_{ij}$) are immediate. Fix $1 < p < 2$ and $N \ge 2$. Let $X_0, X_1 \in M_{2,N}(\mathbb{R}_{>0})$ be any pair of strictly positive matrices such that the segment $X(t) := (1-t) X_0 + t X_1$ ($t \in [0, 1]$) does not lie wholly in the rank-$1$ variety (such pairs are dense in $M_{2,N}(\mathbb{R}_{\ge 0})^2$).

For any $1 \le j < k \le N$, the $2 \times 2$ minor $X_{1j}(t) X_{2k}(t) - X_{1k}(t) X_{2j}(t)$ is a polynomial of degree at most $2$ in $t$, and vanishes if and only if the corresponding minor of $C(t) = X(t)^{\circ 1/p}$ vanishes. Since at least one minor is not identically zero on $[0, 1]$, the set $Z := \{t \in (0, 1) : \mathrm{rank}(C(t)) = 1\}$ has cardinality at most $2$.

Let $\phi(t) := g_p(X(t)) = \lambda_1(t)^q + \lambda_2(t)^q$, where $\lambda_1(t) \ge \lambda_2(t) \ge 0$ are the eigenvalues of $M(t) = C(t) C(t)^T$.
- On $(0, 1) \setminus Z$, $X(t)$ is strictly positive with $\mathrm{rank}(C(t)) = 2$, so $\phi$ is $C^2$ and $\phi''(t) \ge 0$ by Lemma 4.3 and (4.2).
- At any $t_0 \in Z$, we have $\lambda_1(t_0) = \mathrm{Tr}(M(t_0)) > 0$ and $\lambda_2(t_0) = 0$. Since $\det(M(t)) = \sum_{j < k} (C_{1j}(t) C_{2k}(t) - C_{1k}(t) C_{2j}(t))^2$ is $C^\infty$ near $t_0$ and nonnegative with a zero at $t_0$, since $X(t) > 0$ on $[0, 1]$, $\det(M(t))$ is real-analytic and not identically zero, so $\det(M(t)) = c_k (t - t_0)^{2k} (1 + O(|t - t_0|))$ for some integer $k \ge 1$ and $c_k > 0$. Because $\lambda_1(t_0) > 0$, we have $\lambda_2(t) = \det(M(t)) / \lambda_1(t) = \tilde{c}_k (t - t_0)^{2k} (1 + O(|t - t_0|))$ with $\tilde{c}_k > 0$, whence
  $$\lambda_2(t)^q = \Theta(|t - t_0|^{kp}), \qquad \frac{d}{dt}\big(\lambda_2(t)^q\big) = q \lambda_2(t)^{q-1} \lambda_2'(t) = O(|t - t_0|^{kp - 1}) \quad (t \ne t_0).$$
  Since $k \ge 1$ and $p > 1$, $kp - 1 \ge p - 1 > 0$, so $t \mapsto \lambda_2(t)^q$ is $C^1$ at $t_0$ with derivative $0$. Since $\lambda_1(t) = \mathrm{Tr}(M(t)) - \lambda_2(t)$ is $C^1$ near $t_0$ with $\lambda_1(t_0) > 0$, $\phi(t) = \lambda_1(t)^q + \lambda_2(t)^q$ is $C^1$ on all of $[0, 1]$.

Because $\phi \in C^1([0, 1])$ and $\phi'' \ge 0$ on each open subinterval of $(0, 1) \setminus Z$, $\phi'$ is continuous and nondecreasing on all of $[0, 1]$, hence $\phi$ is convex on $[0, 1]$. By continuity of $g_p$ on $M_{2,N}(\mathbb{R}_{\ge 0})$, $g_p$ is convex (and by $1$-homogeneity, subadditive) on all of $M_{2,N}(\mathbb{R}_{\ge 0})$.

**Step 2: (MI-01) for unitarily simultaneously diagonalizable blocks ($1 \le p \le 2$).**
Let $T = \begin{pmatrix} A_1 & \dots & A_N \\ B_1 & \dots & B_N \end{pmatrix}$ be unitarily simultaneously diagonalizable: there exist unitaries $U_1 \in U(r_1)$, $U_2 \in U(r_2)$, $V_j \in U(c_j)$ such that $U_1^* A_j V_j$ and $U_2^* B_j V_j$ are all diagonal. Replacing $T$ by $\mathrm{diag}(U_1^*, U_2^*) T \mathrm{diag}(V_1, \dots, V_N)$ and padding to $d \times d$ blocks ($d = \max(r_1, r_2, c_1, \dots, c_N)$) preserves $\|T\|_p$ and $C_p(T)$ and puts $T$ in diagonal-block form with diagonal entries $a_{j,m}, b_{j,m} \in \mathbb{C}$ ($m = 1, \dots, d$).

Permuting rows and columns by the diagonal index $m$ shows that $T$ is unitarily equivalent to $\bigoplus_{m=1}^d T^{(m)}$, where $T^{(m)} = \begin{pmatrix} a_{1,m} & \dots & a_{N,m} \\ b_{1,m} & \dots & b_{N,m} \end{pmatrix} \in M_{2,N}(\mathbb{C})$. For each $m$, let $|T^{(m)}|$ denote the entrywise modulus matrix. Then $T^{(m)} (T^{(m)})^*$ and $|T^{(m)}| |T^{(m)}|^T$ are $2 \times 2$ PSD matrices with identical diagonal entries and off-diagonal moduli satisfying $|\sum_j a_{j,m} \overline{b_{j,m}}| \le \sum_j |a_{j,m}| |b_{j,m}|$. Hence the eigenvalues of $T^{(m)} (T^{(m)})^*$ are majorized by those of $|T^{(m)}| |T^{(m)}|^T$. Since $x \mapsto x^{p/2}$ is concave for $1 \le p \le 2$,
$$\|T^{(m)}\|_p^p \ge \||T^{(m)}|\|_p^p = g_p(X^{(m)}), \qquad X^{(m)} := \begin{pmatrix} |a_{1,m}|^p & \dots & |a_{N,m}|^p \\ |b_{1,m}|^p & \dots & |b_{N,m}|^p \end{pmatrix}.$$
Summing over $m = 1, \dots, d$ and applying subadditivity of $g_p$ (Step 1) yields
$$\|T\|_p^p = \sum_{m=1}^d \|T^{(m)}\|_p^p \ge \sum_{m=1}^d g_p(X^{(m)}) \ge g_p\!\left(\sum_{m=1}^d X^{(m)}\right) = \|C_p(T)\|_p^p.$$

**Step 3: Diagonal duality gives (MI-01) for $2 \le p' < \infty$ and concavity of $g_{p'}$ on $M_{2,N}(\mathbb{R}_{\ge 0})$.**
Fix $2 < p' < \infty$ and let $p := \frac{p'}{p' - 1} \in (1, 2)$. Let $T$ be a $2 \times N$ diagonal-block matrix with $d \times d$ diagonal blocks, so $T \cong \bigoplus_{m=1}^d T^{(m)}$ under the coordinate permutation. If $T = 0$ the claim is trivial; otherwise let $\hat{Y} := \|T\|_{p'}^{1-p'} (T T^*)^{(p'-2)/2} T$. Then $\|\hat{Y}\|_p = 1$, $\mathrm{Tr}(\hat{Y}^* T) = \|T\|_{p'}$, and crucially $\hat{Y}$ commutes with the same direct-sum decomposition: $\hat{Y} \cong \bigoplus_{m=1}^d \|T\|_{p'}^{1-p'} (T^{(m)} (T^{(m)})^*)^{(p'-2)/2} T^{(m)}$. Hence $\hat{Y}$ is **also** a $2 \times N$ diagonal-block matrix!

By Step 2 applied to $\hat{Y}$ at exponent $p \in (1, 2)$, $\|C_p(\hat{Y})\|_p \le \|\hat{Y}\|_p = 1$. By blockwise Schatten Holder and $2 \times N$ Schatten Holder,
$$\|T\|_{p'} = \mathrm{Tr}(\hat{Y}^* T) = \sum_{j=1}^N \big(\mathrm{Tr}(\hat{Y}_{1j}^* A_j) + \mathrm{Tr}(\hat{Y}_{2j}^* B_j)\big) \le \sum_{j=1}^N \big(\|\hat{Y}_{1j}\|_p \|A_j\|_{p'} + \|\hat{Y}_{2j}\|_p \|B_j\|_{p'}\big) = \mathrm{Tr}\big(C_p(\hat{Y})^T C_{p'}(T)\big) \le \|C_p(\hat{Y})\|_p \|C_{p'}(T)\|_{p'} \le \|C_{p'}(T)\|_{p'}.$$
By unitary invariance, the same inequality holds for all unitarily simultaneously diagonalizable $2 \times N$ block matrices.

Finally, for any $B^{(1)}, B^{(2)} \in M_{2,N}(\mathbb{R}_{\ge 0})$, construct the $2 \times N$ matrix $T$ with $2 \times 2$ diagonal blocks $A_j = \mathrm{diag}\big((B^{(1)}_{1j})^{1/p'}, (B^{(2)}_{1j})^{1/p'}\big)$ and $B_j = \mathrm{diag}\big((B^{(1)}_{2j})^{1/p'}, (B^{(2)}_{2j})^{1/p'}\big)$. Then $\|T\|_{p'}^{p'} = g_{p'}(B^{(1)}) + g_{p'}(B^{(2)})$ and $\|C_{p'}(T)\|_{p'}^{p'} = g_{p'}(B^{(1)} + B^{(2)})$. The inequality $\|T\|_{p'} \le \|C_{p'}(T)\|_{p'}$ gives $g_{p'}(B^{(1)}) + g_{p'}(B^{(2)}) \le g_{p'}(B^{(1)} + B^{(2)})$. Combined with positive $1$-homogeneity, $g_{p'}$ is concave on $M_{2,N}(\mathbb{R}_{\ge 0})$. $\square$

---

## 5. Proof of Theorem 3 (Noncommutative Two-Operator $2 \times N$ Family)

Let $X, Y \in \mathbb{C}^{r \times c}$ be arbitrary complex matrices, and let $M_1, M_2 \in M_{2,N}(\mathbb{R})$ admit a common SVD $M_1 = U \Sigma_1 V^T$, $M_2 = U \Sigma_2 V^T$ where $U \in O(2)$, $V \in \mathbb{R}^{N \times 2}$ satisfies $V^T V = I_2$, and $\Sigma_1 = \mathrm{diag}(\sigma_{11}, \sigma_{12})$, $\Sigma_2 = \mathrm{diag}(\sigma_{21}, \sigma_{22})$. Set $T := M_1 \otimes X + M_2 \otimes Y$.

Fix $1 \le p < \infty$. By Heinavaara's tracial joint spectral measure theorem (arXiv:2310.03227v1, Theorem 1.4, applied to the Hermitianizations $X' = 2^{-1/p} \begin{pmatrix} 0 & \tilde{X} \\ \tilde{X}^* & 0 \end{pmatrix}$ and $Y' = 2^{-1/p} \begin{pmatrix} 0 & \tilde{Y} \\ \tilde{Y}^* & 0 \end{pmatrix}$ after zero-padding $X, Y$ to square size), there exists a positive measure $\mu = p(p+1) \mu_{X', Y'}$ on $\mathbb{R}^2$ such that for all $\alpha, \beta \in \mathbb{R}$,
$$\|\alpha X + \beta Y\|_p^p = \int_{\mathbb{R}^2} |\alpha a + \beta b|^p \, d\mu(a, b). \tag{5.1}$$

Since $T = (U \otimes I_r) \big((\sigma_{11} X + \sigma_{21} Y) \oplus (\sigma_{12} X + \sigma_{22} Y)\big) (V^T \otimes I_c)$, where $U \otimes I_r$ is unitary and $(V^T \otimes I_c)(V \otimes I_c) = I_2 \otimes I_c$, we have
$$\|T\|_p^p = \|\sigma_{11} X + \sigma_{21} Y\|_p^p + \|\sigma_{12} X + \sigma_{22} Y\|_p^p = \int_{\mathbb{R}^2} \big(|\sigma_{11} a + \sigma_{21} b|^p + |\sigma_{12} a + \sigma_{22} b|^p\big) \, d\mu(a, b).$$
For every $(a, b) \in \mathbb{R}^2$, $a M_1 + b M_2 = U \mathrm{diag}(a \sigma_{11} + b \sigma_{21}, a \sigma_{12} + b \sigma_{22}) V^T$, so the integrand is exactly $\|a M_1 + b M_2\|_p^p$. Thus
$$\|T\|_p^p = \int_{\mathbb{R}^2} \|a M_1 + b M_2\|_p^p \, d\mu(a, b). \tag{5.2}$$

Define $B(a, b) \in M_{2,N}(\mathbb{R}_{\ge 0})$ by $B(a, b)_{ij} := |a (M_1)_{ij} + b (M_2)_{ij}|^p$. By (5.1), every entry of $B$ is $\mu$-integrable and
$$\left(\int_{\mathbb{R}^2} B(a, b) \, d\mu(a, b)\right)_{ij} = \|(M_1)_{ij} X + (M_2)_{ij} Y\|_p^p = \big(C_p(T)_{ij}\big)^p.$$
If $\int_{\mathbb{R}^2} \|B(a, b)\|_{\ell_1} \, d\mu(a, b) = 0$, then $T = 0$ and the result is trivial. Otherwise, set $Z := \int_{\mathbb{R}^2} \|B(a, b)\|_{\ell_1} \, d\mu(a, b) \in (0, \infty)$ and define the probability measure $d\nu(a, b) := Z^{-1} \|B(a, b)\|_{\ell_1} \, d\mu(a, b)$ together with the normalized map $\tilde{B}(a, b) := B(a, b) / \|B(a, b)\|_{\ell_1}$ (defined $\nu$-a.e.) taking values in the compact convex simplex $\Delta := \{Y \in M_{2,N}(\mathbb{R}_{\ge 0}) : \sum_{i,j} Y_{ij} = 1\}$.

- **For $1 \le p \le 2$:** By the scalar $2 \times N$ entrywise modulus inequality (as in Step 2 of Section 4.2), $\|a M_1 + b M_2\|_p^p \ge \||a M_1 + b M_2|\|_p^p = g_p(B(a, b))$. By Theorem 2, $g_p$ is continuous, positively $1$-homogeneous, and convex on $\Delta$. Applying Jensen's inequality with respect to the probability measure $\nu$:
  $$\|T\|_p^p \ge \int_{\mathbb{R}^2} g_p(B(a, b)) \, d\mu(a, b) = Z \int_{\mathbb{R}^2} g_p(\tilde{B}) \, d\nu \ge Z \, g_p\!\left(\int_{\mathbb{R}^2} \tilde{B} \, d\nu\right) = g_p\!\left(\int_{\mathbb{R}^2} B \, d\mu\right) = \|C_p(T)\|_p^p.$$
- **For $2 \le p < \infty$:** By the reversed scalar $2 \times N$ entrywise modulus inequality ($x \mapsto x^{p/2}$ is convex), $\|a M_1 + b M_2\|_p^p \le g_p(B(a, b))$. By Theorem 2, $g_p$ is continuous, positively $1$-homogeneous, and concave on $\Delta$, so the exact same simplex-normalization Jensen step reverses both inequalities and yields $\|T\|_p^p \le \|C_p(T)\|_p^p$. $\square$

---

## 6. Theorem 4 (Signed Dual-Lifting Equivalence for $1 \le p \le 2$)

Fix $1 \le p \le 2$, its conjugate exponent $q := p' \in [2, \infty]$, and integers $N, d \ge 1$. For any $C \in M_{2,N}(\mathbb{R}_{\ge 0})$ of rank $2$ (normalized to $\|C\|_p = 1$), its unique dual maximizer $U := (C C^T)^{(p-2)/2} C$ satisfies $\|U\|_q = 1$, $\mathrm{Tr}(U^T C) = 1$, and by Lemma 3.1 has no $(-,-)$ column. Let $S(U) := \{(i, j) \in \{1, 2\} \times \{1, \dots, N\} : U_{ij} \ge 0\}$ and $S(U)^c := \{(i, j) : U_{ij} < 0\}$.

**Theorem 4.** The inequality $\|T\|_p \ge \|C_p(T)\|_p$ holds for all $2 \times N$ block matrices $T$ with $d \times d$ complex blocks if and only if for every $U \in M_{2,N}(\mathbb{R})$ with $\|U\|_q = 1$ arising as $U = (C C^T)^{(p-2)/2} C$ (with $C \in M_{2,N}(\mathbb{R}_{\ge 0})$, $\mathrm{rank}(C) = 2$, $\|C\|_p = 1$) and every family of fixed blocks $(\hat{G}_{ij})_{(i,j) \in S(U)}$ in $\mathbb{C}^{d \times d}$ with $\|\hat{G}_{ij}\|_q \le 1$, there exist blocks $(W_{ij})_{(i,j) \in S(U)^c}$ in $\mathbb{C}^{d \times d}$ with $\|W_{ij}\|_q \le |U_{ij}|$ such that the completed $2 \times N$ block matrix $W$ (with $W_{ij} = U_{ij} \hat{G}_{ij}$ for $(i,j) \in S(U)$) satisfies $\|W\|_q \le 1$.

**Proof.**
Fix such $U$ and $(\hat{G}_{ij})_{(i,j) \in S(U)}$. Define the compact convex set
$$\mathcal{K} := \left\{ W = [W_{ij}] : W_{ij} = U_{ij} \hat{G}_{ij} \text{ for } (i,j) \in S(U), \quad \|W_{ij}\|_q \le |U_{ij}| \text{ for } (i,j) \in S(U)^c \right\}.$$
Let $\mathcal{B}_p := \{Z \in \mathbb{C}^{2d \times Nd} : \|Z\|_p \le 1\}$. Since $\mathcal{K}$ and $\mathcal{B}_p$ are compact convex sets and $(W, Z) \mapsto \mathrm{Re}\,\mathrm{Tr}(Z^* W)$ is bilinear and continuous, Sion's minimax theorem gives
$$\min_{W \in \mathcal{K}} \|W\|_q = \min_{W \in \mathcal{K}} \max_{Z \in \mathcal{B}_p} \mathrm{Re}\,\mathrm{Tr}(Z^* W) = \max_{Z \in \mathcal{B}_p} \min_{W \in \mathcal{K}} \mathrm{Re}\,\mathrm{Tr}(Z^* W).$$
For fixed $Z = [Z_{ij}] \in \mathcal{B}_p$, the inner minimum over each free block $(i, j) \in S(U)^c$ is $\min_{\|W_{ij}\|_q \le |U_{ij}|} \mathrm{Re}\,\mathrm{Tr}(Z_{ij}^* W_{ij}) = -|U_{ij}| \|Z_{ij}\|_p = U_{ij} \|Z_{ij}\|_p$. Taking the supremum over all choices of fixed blocks $\|\hat{G}_{ij}\|_q \le 1$ for $(i, j) \in S(U)$ yields
$$\sup_{(\hat{G}_{ij})} \min_{W \in \mathcal{K}} \|W\|_q = \max_{Z \in \mathcal{B}_p} \left( \sum_{(i,j) \in S(U)} U_{ij} \|Z_{ij}\|_p + \sum_{(i,j) \in S(U)^c} U_{ij} \|Z_{ij}\|_p \right) = \max_{Z \in \mathcal{B}_p} \mathrm{Tr}\big(U^T C_p(Z)\big). \tag{6.1}$$
- *($\Rightarrow$):* If $\|C_p(Z)\|_p \le \|Z\|_p$ for all $Z$, then for every $Z \in \mathcal{B}_p$, $\mathrm{Tr}(U^T C_p(Z)) \le \|U\|_q \|C_p(Z)\|_p \le 1$, so by (6.1) we have $\min_{W \in \mathcal{K}} \|W\|_q \le 1$ (and compactness guarantees an attaining $W \in \mathcal{K}$).
- *($\Leftarrow$):* Given any $T$, if $\mathrm{rank}(C_p(T)) \le 1$ then $\|T\|_p \ge \|C_p(T)\|_p$ holds by Audenaert (2008, Section 4.1). If $\mathrm{rank}(C_p(T)) = 2$, normalize so $\|C_p(T)\|_p = 1$, take $U = (C_p(T) C_p(T)^T)^{(p-2)/2} C_p(T)$, and pick $\hat{G}_{ij}$ achieving $\mathrm{Tr}(\hat{G}_{ij}^* T_{ij}) = \|T_{ij}\|_p$ with $\|\hat{G}_{ij}\|_q = 1$ for $(i,j) \in S(U)$. By hypothesis there exists $W \in \mathcal{K}$ with $\|W\|_q \le 1$; then
  $$\|T\|_p \ge \mathrm{Re}\,\mathrm{Tr}(W^* T) = \sum_{(i,j) \in S(U)} U_{ij} \|T_{ij}\|_p + \sum_{(i,j) \in S(U)^c} \mathrm{Re}\,\mathrm{Tr}(W_{ij}^* T_{ij}) \ge \sum_{i, j} U_{ij} \|T_{ij}\|_p = \mathrm{Tr}(U^T C_p(T)) = \|C_p(T)\|_p. \quad \square$$

**Remark.** Theorem 1 is an explicit constructive realization of Theorem 4 at $p = 1$ ($q = \infty$), where every fixed block $\hat{G}_{ij}$ can be taken unitary, allowing $W W^*$ to be made block-diagonal via a single contraction $K$. By Audenaert's duality (2008, Section 2.1), realizing Theorem 4 for any $p \in (1, 2)$ automatically implies (MI-01) at both $p$ and $p' = p/(p-1) \in (2, \infty)$.

---

## 7. Honest Scope, Limits, and Ruled-Out Routes

1. **What remains open in MI-01:** Arbitrary noncommuting $2 \times N$ block matrices for $1 < p < 2$ and $2 < p < 4$ that do not lie in the families of Theorems 1, 2, 3 or the previously known cases ($2 \times 2$ PSD, rank-$1$ blocks, rank-$1$ $C_p(T)$, proportional rows). In particular, even $2 \times 2$ arbitrary non-PSD blocks at $p = 4/3$ or $p = 3$ remain open.
2. **Numerical evidence on the open range:** Extensive random, structured, and adversarial Adam-ascent searches across $N \in \{2, 3, 4\}$, real and complex blocks of size up to $4 \times 4$, and exponents $p \in \{1.0, 1.3, 1.5, 1.8, 1.9, 2.1, 2.5, 3.0, 3.5\}$ found zero violations of (MI-01) (while immediately breaking the known-false $3 \times 3$ case). Similarly, direct Adam ascent on the exact $p = 2$ derivative
   $$2 f'(2) = \left.2\frac{d}{dp}\big(\|T\|_p^p - \|C_p(T)\|_p^p\big)\right|_{p=2} = \mathrm{Tr}(T T^* \log(T T^*)) - \mathrm{Tr}(M(2) \log M(2)) - \sum_{j=1}^N \Big(S(A_j A_j^*) - a_j^2 \log a_j^2 + S(B_j B_j^*) - b_j^2 \log b_j^2\Big)$$
   found zero violations of $f'(2) \le 0$ for $2 \times N$ (whereas $3 \times 3$ diagonal blocks and Audenaert's $4 \times 4$ scalar matrix both violate $f'(2) \le 0$).
3. **Ruled-out intermediate conjectures (important barriers for future work):**
   - *Noncommutative convexity of $G_p(P_1, \dots, P_N, Q_1, \dots, Q_N) = \mathrm{Tr}\!\left(\left(\sum_j \begin{pmatrix} P_j^{2/p} & P_j^{1/p} Q_j^{1/p} \\ Q_j^{1/p} P_j^{1/p} & Q_j^{2/p} \end{pmatrix}\right)^{p/2}\right)$:* True for $N = 1$ (Carlen-Lieb 2008) and true for commuting $P_j, Q_j$ for all $N$ (our Theorem 2), but **FALSE** for noncommuting $2 \times 2$ PSD matrices at $N = 2, p = 1.1$ (verified curvature violation $> 5 \times 10^{-3}$).
   - *Stronger Holevo bound $H(T T^*) - \sum_j (a_j^2 + b_j^2) H(\hat{\rho}_j) \ge H(M(2))$:* **FALSE** already for $2 \times 2$ diagonal blocks $A_1 = \mathrm{diag}(1,0), B_1 = \mathrm{diag}(0,1), A_2 = \mathrm{diag}(2,0), B_2 = \mathrm{diag}(0,1)$.
   - *Fixed-exponent polar lifting $Y_j = v_j (K^* \hat{G}_j)^{[\alpha]}$ and clipped Sylvester lifting at $q = 4$ ($p = 4/3$):* Both stay remarkably close to $1$, but adversarial testing finds genuine violations of $\|W\|_q \le 1$ (around $3 \times 10^{-4}$ for $\alpha = 1/3$ and $1.3 \times 10^{-6}$ for clipped Sylvester when $y > w_{\max}$). Thus, constructing an explicit completion $W \in \mathcal{K}$ for Theorem 4 at $1 < p < 2$ requires accounting for the nonlinear Schatten-$q$ norm term in the stationarity condition.
   - *Collapsing $T$ to $T T^*$ alone:* For $2 < p < 4$ ($1 < q = p/2 < 2$), King's $2 \times 2$ PSD inequality on $T T^*$ reverses direction, and the $q \to 1^+$ derivative gives an upper bound on $H(T T^*)$ rather than the required lower bound; any proof for $2 < p < 4$ must retain the decomposition $T T^* = \sum_j \rho_j$.
