# Real GTZ: a fourth moment bound and a restriction on scalar lifts

## Results

Write $b(U)=1/\max_I\sigma_{\min}(U_I)^2$ for a real matrix with orthonormal columns, with the maximum over square row selections. Thus $t(r,n)^2=\max_U b(U)$. Put $p=\min(r,n-r)$ and $m=n-p$.

1. For $p\ge2$,
   $$
   t(r,n)^2\le m+1+(p-1)\sqrt{m(m+1)/2}<pm+1.
   $$
   A stronger computable estimate in (4) gives
   $$
   \limsup_{p\to\infty}\frac{t(r,n)}{\sqrt{pm}}<\frac{6879}{10000}.
   $$
   The limsup is uniform over $m\ge p$. This improves a coefficient, with no change in exponent.
2. For every fixed real scalar lift $T(U)=[U\otimes a, I\otimes C]$ with $[a,C]$ isometric and $d\ge2$ rows, the optimal one-step squared cost is $b(T(U))=A b(U)+O_{a,C}(1)$ with **$A\le d$**. We give an exact scalar threshold recurrence as well. Iteration with the same gadget keeps $b(U_k)/n_k$ bounded. The proof uses real signs.

3. The sharp weighted inequality is preserved by the block construction of Section 4, including unrestricted iteration with auxiliary rank or corank at most two. Section 5 reduces a possible weighted rank-three failure to six rows with simultaneous positive definite constraints.

These conclusions do not prove the sharp real conjecture or decide the universal constant question for arbitrary real frames. No priority claim is intended.

## 1. Fourth powers of real minors

Completing $U$ to an orthogonal matrix $[U,V]$ gives the same least singular value for $U_I$ and $V_{I^c}$. Indeed their squared minima both equal $1-\|U_{I^c}\|_2^2$ by taking the column Gram of the first and the row Gram of the second. Hence assume $U$ has $p$ columns. It suffices to handle matrices for which every maximal minor is nonzero. These are dense by adding a small multiple of a Vandermonde matrix on distinct nodes (each minor is a nonzero polynomial in the perturbation parameter) and normalizing the columns by the inverse square root of the Gram matrix. The maximum of finitely many least singular values is continuous and positive.

Let $P=UU^T$, $q_S=\det P_{SS}$, $Z_j=\sum_{|S|=j}q_S^2$, $Z_0=1$. Sample a basis $B$ with probability $q_B^2/Z_p$. Put $M=(U_BU_B^T)^{-1}$ and $T=\mathbb E\operatorname{tr}M$, $E=\mathbb E e_2(M)$ where $e_2$ sums principal minors of order two. We will use
$$
\mathbb E\operatorname{tr}(M^2)=(m-p+2)T+2E,\qquad
T=Z_{p-1}/Z_p,\qquad E=Z_{p-2}/Z_p. \tag{1}
$$
In fact the complementary minor formula gives $q_B e_j(M)=\sum_{S\subset B, |S|=p-j} q_S$. Also $\sum_{B\supset S}q_B=q_S$. To see this, project the remaining rows onto the orthogonal complement of the span of the rows in $S$. In orthonormal coordinates there, the residual matrix has orthonormal columns and the squared residual maximal minors are $q_B/q_S$. Apply Cauchy-Binet. These identities give the two ratios.

For the first identity write $W=U_{B^c}U_B^{-1}$ so $M=I+W^TW$. Write $F=\|W\|_F^2$, $G=e_2(W^TW)$. By row replacement each entry squared is $q_{B-i+a}/q_B$ and each two-row minor squared is $q_{B-\{i,j\}+\{a,b\}}/q_B$. Here $i,j$ are inside the basis and $a,b$ outside. In the expansion of $\operatorname{tr}((W^TW)^2)$,

* The expected sum of fourth powers of entries is $pm$, by reversing each exchange.
* Terms sharing exactly one index contribute $(n-2)\mathbb E F$. For example, for fixed common outside row $a$, the weighted numerator for distinct $i,j$ is $q_{B-i+a}q_{B-j+a}$. The resulting ordered adjacent bases admit $p-1$ preimages, one for each common element $a$. A common inside column gives $m-1$ preimages by choosing the missing element outside their union.
* Terms with both pairs distinct contribute $2\mathbb E G$. Fix the common $p-2$ rows and the four varying indices. Modulo the common rows, use two-dimensional signed minors $f_{ij}$ scaled so $f_{ij}^2=q_{S\cup\{i,j\}}$. Set $x=f_{12}f_{34}$, $y=-f_{13}f_{24}$, $z=f_{14}f_{23}$. Expansion gives $x+y+z=0$. For basis pair 12 the product of the four exchange entries times $q_B^2$ is $-yz$ by Cramer's rule, as for 34. For 13 and 24 it is $-xz$, and for 14 and 23 it is $-xy$. Each occurs four times in the trace. Their sum is $-8(xy+yz+zx)=4(x^2+y^2+z^2)$, whereas the six weighted squared two-row minors sum to $2(x^2+y^2+z^2)$. This calculation uses real entries.

Add $p+2F$ to the trace expansion and use $e_2(M)=\binom p2+(p-1)F+G$ to get (1).

For any symmetric $M$, subtract its mean eigenvalue. The largest deviation squared is at most $(p-1)/p$ times the sum of squared deviations by Cauchy-Schwarz on the other $p-1$ deviations. Taking expectations and using $(\operatorname{tr}M)^2=\operatorname{tr}(M^2)+2e_2(M)$ gives
$$
 b(U)\le \mathbb E\lambda_{\max}(M)\le
 \frac Tp+\sqrt{\frac{p-1}{p}\left[\frac{p-1}{p}(m-p+2)T+
 \frac{2(p-2)}p E\right]}. \tag{2}
$$

## 2. A recursion for the ratios

Define $b_k=(p-k+1)Z_{p-k+1}/(k^2 Z_{p-k})$ for $1\le k\le p$. For $|S|=p-k$ put $N=m+k$ and denote the projected remaining rows by $v_i\in\mathbb R^k$, as in the Cauchy-Binet argument. Write $l_i=\|v_i\|^2=q_{S+i}/q_S$. Then $\sum_i l_i=k$. Averaging $\sum l_i^2$ with weights $q_S^2/Z_{p-k}$ gives $k^2 b_k$, so $b_k\ge1/(m+k)$. Since $T=p/b_1$ and $E=p(p-1)/(4b_1 b_2)$, substitution of these basic lower bounds into (2) gives the first displayed estimate of the paper. Strict improvement over $pm+1$ follows from $m>1$.

For a sharper estimate put $L_p=1/(m+p)$ and work downwards for $k=p,\ldots,2$:
$$
 L_{k-1}=\max\left\{\frac1{m+k-1},\frac2{m+k}
 -\frac{1-2/((k-1)(k+2))}{(m+k)^2 L_k}\right\}.\tag{3}
$$
Then $b_k\ge L_k$. In particular the following is an all-dimension bound:
$$
 t(r,n)^2\le \frac1{L_1}+
 \frac{p-1}{\sqrt{pL_1}}\sqrt{m-p+2+\frac{p-2}{2L_2}}. \tag{4}
$$

To prove (3), take $Q_{ij}=l_i l_j-(v_i^T v_j)^2$, including zero diagonal. Off the diagonal this is $q_{S+i+j}/q_S$. The row sums are $(k-1)l_i$. The matrix factors as the Gram matrix of $v_iv_i^T$ under the form $(X,Y)\mapsto\operatorname{tr}X\operatorname{tr}Y-\operatorname{tr}(XY)$ on symmetric matrices. This form is positive on the scalar line and negative definite on the traceless subspace of dimension $h=(k-1)(k+2)/2$. Hence any compression of $Q$ has at most $h$ negative eigenvalues.

In a basis starting with $e=\mathbf1/\sqrt N$, let $a_0=e^T Qe=k(k-1)/N$. The compression to $e^\perp$ has trace $-a_0$, so its squared Frobenius norm is at least $a_0^2/h$. Counting the first row and column gives
$$
 \|Q\|_F^2\ge 2\|Qe\|^2-(1-1/h)a_0^2
 =\frac{2(k-1)^2}N\sum_i l_i^2-(1-1/h)\frac{k^2(k-1)^2}{N^2}.
$$
The weighted mean on the left is $(p-k+1)(p-k+2)Z_{p-k+2}/Z_{p-k}=k^2(k-1)^2 b_k b_{k-1}$ by counting ordered deletions. Divide by $k^2(k-1)^2 b_k$ and use monotonicity in $b_k$. This proves (3) and hence (4).

For the uniform asymptotic estimate start at $K=32$ with $H_K=1$ and put $H_{k-1}=2-(1-1/h)/H_k$ down to $k=2$. For any sequence $m\ge p\to\infty$, the basic bound at $K$ gives $\liminf m L_K\ge1$. Formula (3) then gives $\liminf m L_j\ge H_j$ for $j=1,2$ by finitely many continuous increasing steps. Dividing (4) by $pm$ and taking square roots yields
$$
 \limsup\frac{t(r,n)}{\sqrt{pm}}\le(2H_1H_2)^{-1/4}<6879/10000.
$$
The last comparison uses only rational arithmetic as checked in the verifier.

## 3. Scalar real lifts, including varying gadgets

Let $U$ be an $n$ by $r$ isometry with $1\le r<n$, and let $B=[a,C]$ have orthonormal columns, where $a$ is a single real column, $C$ has $c$ columns and $B$ has $d\ge2$ rows. The lift $T(U)=[U\otimes a,I_n\otimes C]$ is isometric with $dn$ rows and $r+nc$ columns. A stronger conclusion than the fixed-gadget statement holds.

**Theorem.** For any fixed $D\ge2$, any sequence of these lifts with $2\le d\le D$ at each step, starting at an arbitrary real isometry $U_0$, satisfies
$$
 \sup_k b(U_k)/n_k<\infty.
$$
The gadget may vary arbitrarily with the step and the parent. There is no uniform lower bound assumed on its nonzero minors.

### Selection and exact threshold recurrence

A nonsingular lifted selection uses at least $c$ rows per group to recover the local unknowns and at most $c+1$ by local rank. Thus exactly $r$ groups are high (size $c+1$), indexed by $I$, and the others low (size $c$). In a high group $H$ one must invert $B_H$, and in a low group $L$ one must invert $C_L$. Once the high groups recover their scalar inputs, invertibility is equivalent to that of $U_I$. These necessities also suffice by back substitution.

For $t>0$ discard local sets with $C_S^T C_S-tI$ not positive definite. For the remaining sets put
$$
 f_S(t)=a_S^T a_S-t-a_S^T C_S(C_S^T C_S-tI)^{-1} C_S^T a_S.
$$
Let $h(t),l(t)$ be the respective maxima for high and low sets, requiring both families nonempty. Use the usual empty-matrix conventions if $c=0$. Then
$$
 b(T(U))^{-1}=\sup\{t>0:\ h(t)+(b(U)-1)l(t)>0\}. \tag{5}
$$
Indeed strict positivity of the selected column Gram minus $tI$ is equivalent, by eliminating the local blocks, to positivity of $U^T\operatorname{diag}(f_S(t))U$. Here $U^TU=I$ distributes the subtraction of $tI$. Maximizing each coefficient separately is optimal. A low coefficient is at most $-t$ by minimizing $\|a_L+C_L y\|^2-t(1+\|y\|^2)$ and testing the solution with zero residual. Hence positivity needs $h>0$ and the best parent selection maximizes $\lambda_{\min}(U_I^TU_I)$. The resulting inequality is (5). The strict threshold avoids assumptions about invertibility at the endpoint.

### Leading coefficient

For nonsingular local choices set
$$
 \alpha_H=\|e_1^T B_H^{-1}\|^2,
 \quad \beta_L=1+\|C_L^{-1}a_L\|^2,
 \quad \alpha=\min_H\alpha_H,\quad \beta=\min_L\beta_L.
$$
Write $b=b(U)$. For every admissible pair,
$$
 \alpha[1+\beta(b-1)]\le b(T(U))\le
 \alpha_H\beta_L b+\|B_H^{-1}\|^2+\|C_L^{-1}\|^2. \tag{6}
$$
For the lower bound choose a unit vector $x$ minimizing $\|U_I x\|^2=g\le1/b$. In each high group use the least-squares local unknown for scalar input $(Ux)_i$. The squared residual is $(Ux)_i^2/\alpha_H$, since the constraint on the output is its pairing with the first inverse row. In low groups cancel exactly. The total output squared is at most $g/\alpha$, and the input squared is at least $1+(\beta-1)(1-g)$. For the upper bound take a best parent and repeat $H,L$ in their respective groups. For high and low data of norms $u,v$, the recovered high scalars have squared norm at most $\alpha_H u^2$. The recovered parent unknown has squared norm at most $b\alpha_H u^2$ and the resulting low scalars at most $(b-1)\alpha_H u^2$ by isometry. The high local unknowns cost at most $\|B_H^{-1}\|^2u^2$. The low local unknowns have norm at most
$\sqrt{(\beta_L-1)(b-1)\alpha_H}\,u+\|C_L^{-1}\|v$.
Square by Cauchy-Schwarz and add the bounds to get (6). Thus $A=\alpha\beta$.

### A quantitative real sign argument

Write $F=\ker C^T$, $G=\operatorname{range} B$, so $F\cap G=\mathbb R a$ and $F\ominus\mathbb Ra=G^\perp$. In particular $v^Tw=(a^Tv)(a^Tw)$ on $F\times G$. For
$0<\delta\le1/(16d^{3/2})$ we will find unit vectors $v\in F,w\in G$ such that
$$
 (v^Tw)^2\ge 1/d-8\sqrt d\,\delta, \tag{7}
$$
with $v$ zero on $d-c-1$ coordinates and $w$ zero on $c$ coordinates. For either vector, in its space of dimension $s$, the $s-1$ designated coordinate functionals have successive Gram-Schmidt lengths at least $\delta$ in a suitable order. The latter condition gives quantitative control even near degenerate gadgets.

Here are the details. For a subspace $J$ of dimension $s$ consider the finitely many unit vectors on lines obtained by setting $s-1$ coordinates to zero with the specified length condition. Include both signs. For every unit $x\in J$ one of these vectors $v$ satisfies
$$
 x^Tv\ge1/(2\sqrt d),\qquad |v_i|\le\delta\quad\text{if } x_i v_i\le0. \tag{8}
$$
To prove it, start in $M=J$ and call a coordinate active when its functional on $M$ has norm at least $\delta$. Inactive coordinates stay inactive under restriction. Keep signs prescribed by $x$ on active coordinates, requiring zero if $x_i=0$. Starting at $x$, decompose the current nonzero vector as follows. In dimension one, take its unit direction. Otherwise, if an active coordinate vanishes on the current vector, restrict to its kernel and continue. If none vanish, the active signs define a cone in $M$. The functional summing the signed active coordinates is strictly positive on every nonzero point in this cone, since the total squared inactive mass of a unit vector is at most $d\delta^2<1$. Its fixed positive level in the cone is compact by this same bound. Move along a nonzero line direction in that level through the current vector and split it as a convex combination of the two boundary endpoints. Each endpoint allows a kernel restriction. This terminates because each restriction lowers dimension and its functional norm equals the next Gram-Schmidt length.

Thus $x$ is a nonnegative combination of the stated unit vectors with the sign condition. For any one of them the dot product with the original sign vector (assign either sign at zeros) is at least $1-2d\delta\ge1/2$, using $\|v\|_1\ge1$. The sum of coefficients is therefore at most $2\sqrt d$. Pairing with $x$ proves (8).

For each such unit vector take the open patch on the unit sphere where $x^Tv>1/(3\sqrt d)$ and $x_i v_i>0$ whenever $|v_i|>\delta$. By (8) these patches cover. Choose continuous probability weights supported where the patch conditions hold, for instance normalize the positive parts of the minima of the strict margins. Define
$$
 g_J(x)_i=\mathbb E_v[v_i |v_i|]
$$
on the unit sphere under these weights. Extend by positive homogeneity of degree one and set $g_J(0)=0$. This is continuous, $\|g_J(x)\|\le\|x\|$, and for unit $x$
$$
 x^T g_J(x)\ge 1/(9d^{3/2})-2\sqrt d\,\delta^2>0.
$$
Indeed $\sum |x_i|v_i^2\ge(x^Tv)^2/\|x\|_1$ and wrong signs cost at most $2\delta^2\|x\|_1$.

The indicated weights respect simultaneous sign reversal of $x,v$, so $g_J$ is odd. On the unit sphere of the **external** direct sum $F\oplus G$, of sphere dimension $d$, the map $(X,Y)\mapsto g_F(X)-g_G(Y)$ is continuous and odd into $\mathbb R^d$. By Borsuk-Ulam it has a zero. Neither component is zero by strict positivity above.

For completeness, the odd-map fact follows by a parity count. Triangulate the sphere by radial projection of the boundary of the cross polytope, with successive barycentric subdivisions preserving the nested coordinate spheres and their two hemispheres. Mesh tends to zero since subdivision reduces simplex diameter by a factor at most $d/(d+1)$ before radial projection, which is uniformly continuous there. A nonvanishing odd map into $\mathbb R^d$ would label vertices antipodally by the signed index of the largest absolute output coordinate, breaking ties by least index. Fine enough mesh excludes edges with opposite labels by uniform continuity and a positive minimum of the maximum absolute coordinate. Call a simplex alternating if its absolute labels are distinct and in increasing absolute order the signs alternate. Call it positive if it starts positive. Each $j$-simplex for $j\ge1$ has an odd number of positive alternating facets exactly when it is alternating. Indeed repeated absolute labels give zero or two such deletions, since repeats have equal sign. For distinct absolute labels an alternating string has one positive end deletion, while a nonalternating string permits only deletion from a sole adjacent equal-sign pair, giving zero or two. Summing over the upper $j$-hemisphere cancels interior facets twice. Thus the parity of all alternating top simplices there equals that of positive alternating facets on its equator. By antipodality the latter counts all alternating simplices in the upper hemisphere one dimension lower, modulo two. Start with one vertex at dimension zero. At dimension $d$ an alternating simplex would require $d+1$ absolute labels, a contradiction.

Normalize $X,Y$ individually to unit length and draw the corresponding vectors $v,w$ independently. Their signed second moment vectors are positive multiples of the same vector $R$ with $\|R\|_1=1$. Each signed moment vector has 1-norm at least $1-2d\delta^2$, since the smaller of the two sign contributions at each index is at most $\delta^2$. Therefore
$$
 \sum_i\mathbb E v_i^2\mathbb E w_i^2\ge(1-2d\delta^2)^2/d.
$$
Relative to the sign of $R_i$ (either choice at zero), each distribution has wrong-sign squared mass at most $\delta^2$ per coordinate. Hence the expected sum of $|v_i w_i|$ over opposite signs is at most $2\delta\sqrt d$ by Cauchy-Schwarz. Expanding the dot product squared, its negative cross terms cost at most twice this sum, since $\sum |v_iw_i|\le1$. This gives (7) in expectation and hence for some pair.

### Translating the signs back to selections

Write $J_v$ for the designated zeros of $v$ and $H=J_v^c$. In an orthonormal basis of $F$ ending in $v$, the determinant on $J_v$ of the other columns has magnitude at least $\delta^{d-c-1}$ by Gram-Schmidt. The absolute complementary minor on $H$ of $[v,C]$ has the same magnitude, by completing to an orthogonal matrix and using the complementary minor formula. Restricted to $H$, $v_H$ is a unit vector orthogonal to $C_H$. Replacing $v$ by $a$ multiplies the absolute determinant by $|a^Tv|$. Likewise for the designated zeros $L$ of $w$, in a basis of $G$ ending in $w$, replacing the first $c$ basis columns on $L$ by $C_L$ multiplies the determinant magnitude by $|a^Tw|$. This follows by the same complementary minor formula in the $(c+1)$-dimensional change of orthonormal basis, since $w_L=0$. Consequently
$$
 |\det B_H|\ge\delta^{d-c-1}|a^Tv|,\qquad
 |\det C_L|\ge\delta^c|a^Tw|.
$$
Both final factors are at least $1/\sqrt{2d}$ by (7). Moreover $v_H^TB_H=(a^Tv)e_1^T$ and $w=(a^Tw)(a-C C_L^{-1}a_L)$, so $\alpha_H\beta_L=1/(v^Tw)^2$. Sending $\delta$ to zero proves $\alpha\beta\le d$. This leading constant is attained for $c=0$ and $a_i=1/\sqrt d$.

For a uniform bound, all local singular values are at most one, so the two squared inverse norms in (6) sum to at most $4d\delta^{-2(d-1)}$. Using $1/(1-u)\le1+2u$ for $0\le u\le1/2$ gives
$$
 b(T(U))\le (d+16d^{5/2}\delta)b+4d\delta^{-2(d-1)}.
$$
Set $\gamma=1/(2D-1)$ and $\delta=b^{-\gamma}/(16D^2)$, valid since $b\ge1$. With $K=1+4(16D^2)^{2(D-1)}$ we get $b(T(U))\le d(b+K b^{1-\gamma})$. For $s_k=b(U_k)/n_k$ concavity gives $s_{k+1}^{\gamma}\le s_k^{\gamma}+\gamma K n_k^{-\gamma}$. Since $n_k\ge 2^k n_0$,
$$
 \sup_k s_k\le\left(s_0^\gamma+\frac{\gamma K n_0^{-\gamma}}{1-2^{-\gamma}}\right)^{1/\gamma}.
$$
This concludes the varying-gadget proof.

## 4. A sharp weighted closure theorem

For a subspace $V\subseteq\mathbb R^n$, call the following the weighted property. For every $w_i>0$ with $\sum w_i\le1$, some set $I$ of size $\dim V$ satisfies
$$
 \sum_{i\in I}x_i^2/w_i\ge\|x\|^2\qquad(x\in V).
$$
Say that $V$ is stable if every positive diagonal rescaling of $V$ has the weighted property. With total weight strictly below one the inequality can be made strict on nonzero vectors by increasing all weights by a common factor first.

**Closure theorem.** Start with a stable $V$. At coordinate $i$ independently take an isometry $[a_i,C_i]$ of size $d_i$ by $1+c_i$ and form the space of block vectors
$$
 (a_i x_i+C_i y_i)_{i=1}^n,\qquad x\in V,\quad y_i\in\mathbb R^{c_i}.
$$
If the space of $(a_i u+C_i y,u)$ in $\mathbb R^{d_i+1}$ is stable for each $i$, the new space is stable. In particular starting with rank or corank at most two and iterating with $\min(c_i+1,d_i-c_i)\le2$ always gives the sharp GTZ bound, even for arbitrarily large and unequal group sizes. This includes every local gadget of at most four rows.

**Proof.** First prove the weighted property, using total weight strictly less than one. The endpoint follows by scaling the weights up to the desired values from below, and taking a subsequence with the same selected indices. Choose numbers $p_i$ strictly above each group's total weight, summing to less than one. Work locally, dropping index $i$ and writing $p=p_i$. For a subset $S$ of actual rows consider
$$
 Q_S(u,y)=\sum_{j\in S}(a_j u+(Cy)_j)^2/w_j-u^2-\|y\|^2.
$$
Only use sets positive definite on $u=0$ in the $y$ variables. Write $f_S=\min_y Q_S(1,y)$, so $Q_S(u,y)\ge f_S u^2$. For low sets of size $c$, $C_S$ must be invertible and $f_S\le-1$ by cancellation. Denote the maximal low and high values by $l,h$, high meaning size $c+1$.

For every $t>0$ apply stability to the space $(au+Cy,\sqrt t\,u)$ with extra weight $1-p$. A strict selection omitting the extra row requires $h>t$. A strict selection including it requires $l>-tp/(1-p)$, by subtracting the full extra squared norm $tu^2$ in either case. For small $t$ the latter is impossible and for large $t$ the former is impossible since there are finitely many sets. Thus both maxima exist. At $t=h$ the second alternative gives
$$
 h-l>(-l)/p.
$$
Apply the weighted property to $\operatorname{diag}(\sqrt{-l_i})V$ with weights $p_i$. Take local high maximizers on the resulting parent selection $I$ and low maximizers elsewhere. The sum of the $Q_S$ is at least
$$
 \sum_{i\in I}(h_i-l_i)x_i^2-\sum_i(-l_i)x_i^2\ge0.
$$
The size is correct and isometry identifies the subtracted norms with the full block norms. Finally, after positive diagonal scaling in each group by $D_i$, orthonormalize $D_i C_i$ to $C_i'$ and resolve $D_i a_i$ into its projection on these columns and a residual $s_i a_i'$ of positive length $s_i$. Absorb the projection into the free local variables. The new parent is $\operatorname{diag}(s_i)V$ and the new auxiliary space is obtained from the old by scaling the actual rows by $D_i$ and the extra coordinate by $s_i$. All hypotheses persist. This proves stability.

For completeness the low-rank inputs follow from the weighted elimination of [Sun](https://arxiv.org/html/2611.34506v1#S2) and the complement argument in [Holden, Section 7](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/holden-ra18-2026-09-13/manuscript/ra18.tex), reproduced here. Rank one follows by taking the largest ratio of squared coordinate to weight, and full rank is immediate. For an isometry $U$ spanning $V$ and complement $Z$, with $W=\operatorname{diag}(w_i)$ and each $w_i<1$, the desired selection is equivalent to
$$
 U_IU_I^T\succeq W_I\iff Z_I^T(I-W_I)^{-1}Z_I\preceq I
 \iff Z_{I^c}^T(I-W_{I^c})^{-1} Z_{I^c}\succeq Z^T W(I-W)^{-1} Z.
$$
The first reformulation uses equal spectra of the two square Gram matrices after weighting. The last condition is the weighted property on $\operatorname{range}((W(I-W)^{-1})^{1/2}Z)$ with the same weights. This proves corank one. For rank two, let $b_i$ be the rows of $U$ divided by $\sqrt{w_i}$. Keep $\sum w_i b_i^T b_i=I$ fixed. Whenever more than three rows remain, the matrices $b_i^T b_i$ are dependent in the three-dimensional space of symmetric matrices. Add a multiple of that dependence to the weights, choosing the sign so the sum does not increase, until one weight first vanishes. Drop zeros and repeat. With two or three rows the new isometry with rows $\sqrt{w_i'}b_i$ has full rank or corank one, so two retained $b_i$ suffice for the original inequality. Complementation now gives corank two. All these results apply to arbitrary subspaces of the indicated dimensions and hence imply stability.

## 5. Consequences for minimal counterexamples

The closure theorem also gives a necessary separation condition. If the weighted assertion ever fails, take a failure with the fewest coordinates, in any rank. Each partition into parts of sizes at least two must satisfy
$$
 \dim \pi_A V+\dim\pi_{A^c}V\ge \dim V+2,
$$
where $\pi$ denotes coordinate restriction. Indeed if the difference is zero the space is a direct sum of its restrictions and independent selections work. If it is one, the subspace supported on each side has codimension one in that side's restriction. Choose a unit vector $a_i$ orthogonal to the supported subspace within the restriction, and take $C_i$ an orthonormal basis of the supported subspace. The two remaining scalar coefficients run over a line. Both auxiliary spaces in Section 4 have fewer coordinates than the original, so they are stable by minimality. Apply closure with this line as parent. The same proof works for a minimum failure in a fixed rank bound, since the auxiliary dimensions are the ranks of the restrictions.

For example, rank three satisfies the sharp weighted assertion whenever the rows lie in a union of two planes through zero. Partition the rows according to the planes, assigning intersections arbitrarily. Each restriction has rank at most two, and the difference above is at most one. The direct sum and line arguments apply without minimality because both auxiliary spaces have rank at most two.

There is an additional rank-three reduction. If any weighted rank-three failure exists, it can be represented on exactly six coordinates with the following simultaneous properties.

* For the isometry $U$ its six row outer products form a basis of the symmetric three by three matrices. There is a positive definite $X$ of trace one such that $u_i X u_i^T=w_i$ for all six rows $u_i$.
* For an isometric complement $Z$ with rows $z_i$, its six row outer products also form a basis. There is a positive definite $Y$ with $z_i Y z_i^T=1-w_i$ and trace five.

To see this, increase weights to sum one, preserving failure, then apply the same dependence elimination as for rank two, now in dimension six. Dropping rows preserves failure as it preserves the retained scaled rows. Five or fewer rows are impossible by corank at most two. The six remaining weights must sum to at most one and can again be increased to sum one. For **any** six-row weighted failure the scaled rows $b_i=u_i/\sqrt{w_i}$ must have independent outer products by the same argument. Thus $b_i X b_i^T=1$ defines a unique symmetric matrix with $\operatorname{tr}X=1$. If it is not positive definite choose a nonzero vector $v$ with $v^TXv\le0$ and write $vv^T=\sum \gamma_i b_i^Tb_i$. Then $\sum \gamma_i\le0$. Increase weights along $\gamma$ until a coordinate vanishes. The retained weighted Gram is now $M=I+t vv^T\succeq I$. Whiten the retained scaled rows by $M^{-1/2}$ and use the five-row result. Undoing the whitening gives a selection dominating $M$ and hence $I$, impossible. This proves positive definiteness.

For the second assertion use the complement equivalence in Section 4. With $A=Z^TW(I-W)^{-1}Z$, the isometry $(W(I-W)^{-1})^{1/2} Z A^{-1/2}$ must also fail at weights $w$. Applying the first assertion to it and undoing the congruence gives $Y=A^{-1/2}X' A^{-1/2}$ with the stated properties. In particular any rank-three frame whose rows all satisfy a common nonzero homogeneous quadratic equation obeys the sharp weighted result, since its row outer products span at most five dimensions. The six-coordinate restrictions above are necessary conditions only.

## 6. Reproduction, sources and scope

Run `python3 -B verify.py` here. It rejects optimized execution. The script checks the finite rational comparison, algebraic identities, exact small-frame instances, and the saved search candidates. The universal arguments, including the sphere argument, are mathematical proofs in this document. The script is not a formal proof checker.

The exploratory scripts `search.py 27` and `lifts.py` use NumPy and SciPy. The first uses QR and smoothed minimax optimization, evaluating every square selection per objective. The second optimizes the two local determinant ratios for the leading coefficient. Neither numerical optimization certifies an optimum. For each of the eight saved direct-search matrices the verifier interprets every binary64 entry as a dyadic rational and clears a common denominator to give an integer matrix $A$. For $U=A(A^TA)^{-1/2}$ the strict test $\sigma_{\min}(U_I)^2>1/n$ is precisely $nA_I^T A_I-A^TA\succ0$. Sylvester's criterion gives the following exact counts.

| $(n,r)$ | Strictly good | Enumerated |
|---|---:|---:|
| (8,3) | 3 | 56 |
| (8,4) | 1 | 70 |
| (9,3) | 1 | 84 |
| (9,4) | 1 | 126 |
| (10,4) | 1 | 210 |
| (10,5) | 1 | 252 |
| (12,4) | 28 | 495 |
| (12,6) | 44 | 924 |

The [RA-18 catalog](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/randomized-and-low-rank-approximation/RA-18/README.md) records the conjecture, [Holden's complex construction](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/holden-ra18-2026-09-13/manuscript/ra18.tex), [Sun's weighted rank-two theorem](https://arxiv.org/html/2611.34506v1), and the [six- and seven-row unweighted results](https://arxiv.org/html/2612.26932v1#S3.SS3). The weighted six-row problem does not follow from the unweighted six-row theorem. For small fixed ranks other estimates can be better, including [Petkov's rank-three bound](https://hexagonmath.org/pdf/2612.02360v1). The asymptotic estimate here concerns growing rank and corank.

**Scope and limits.** No real counterexample was found. The coefficient improvement leaves open any power saving or even a little-o improvement. The bounded-growth proof concerns one transmitted scalar per group with bounded gadget sizes. The sharp closure result needs the stability hypotheses of Section 4. Neither excludes unrestricted multi-column lifts. The generic weighted six-row rank-three case and the unrestricted conjecture remain unresolved by this work.
