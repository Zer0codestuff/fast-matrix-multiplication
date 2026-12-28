# Sharp square-root stability of the Fong–Tsui operator criterion

28 December 2026. **Theorem.** For every bounded operator $T$ on a complex Hilbert space, write $A=\operatorname{Re}T=(T+T^*)/2$, $B=\operatorname{Im}T=(T-T^*)/(2i)$, $e=\|(|T|-|A|)_+\|$. Then

$$\operatorname{dist}(T,\{\text{bounded self-adjoint operators}\})=\|B\|\le 2^{18}\sqrt{e\|T\|}.$$

In particular, $|T|\le|A|+\varepsilon I$ implies a dimension-independent bound with the optimal exponent $1/2$ in the one-sided order error $\varepsilon/\|T\|$. No invertibility, spectral gap, compactness, finite dimension, or trace is needed. The numerical constant is not claimed optimal. In the nontrivial range $0<\varepsilon\le\|T\|$, the proof also bounds $\||T|-|A|\|\le1031\sqrt{\varepsilon\|T\|}$.

## 0. Direct prior and scope

Fong–Tsui, *J. Operator Theory* 5 (1981), 73–76, posed the operator implication $|T|\le|\operatorname{Re}T|\Rightarrow T=T^*$ and proved finite-dimensional and compact cases. The recent direct paper Aouichaoui–Kittaneh–Ma, [arXiv:2609.16236v1](https://arxiv.org/html/2609.16236v1), Theorem 1.1 and §2, proves the exact conjecture on arbitrary Hilbert spaces. Its predecessor, Ma's [arXiv:2609.10797v1](https://arxiv.org/html/2609.10797v1), §4, proves a dimension-free approximate criterion with exponent $1/8$; §5 explicitly leaves its optimality unresolved and records the scalar obstruction to exponents larger than $1/2$. The latter manuscript was superseded by the joint exact paper, so the exact implication is credited to the joint result. We also credit Ma's positive Sylvester inverse and local estimate (Lemmas 2.1, 2.2, 2.4), reproduced below. Stanković's December paper [arXiv:2612.10021v1](https://arxiv.org/html/2612.10021v1), Theorems 4.2, 4.6 and 4.9, gives important exact functional and near-order extensions of the criterion; it is not the approximate-order exponent theorem.

The new step is a multiscale **physical spectral-block estimate**: retain the compressed square of the imaginary part, and use its positive cross-block Cauchy inequality before inverting separated commutators. This improves the quantitative exponent $1/8$ in the predecessor to the sharp $1/2$ without any assumption beyond the original approximate order. Direct current arXiv/GitHub/2025–26 searches for quantitative Fong–Tsui stability, square-root exponent and sharpness found the above comparators, not an equal-scope square-root theorem. This is a bounded prior assessment. The result is a pure operator norm inequality and does not concern solving numerical Sylvester equations.

## 1. Local physical-square estimate

By scaling, suppose $\|T\|=1$ and $0<\varepsilon\le1$. Put $P=|A|$, $R=P+\varepsilon I$, $X=|T|$, $K=R-X$, $d=\|K\|$. Then $0\le K\le R$, $P\le I$, and $K^2\le dK$. The actual inequality is

$$ H K+K H+B^2+i[A,B]\le 2\varepsilon P+\varepsilon^2 I,\qquad H=R-dI/2. \tag{1}$$

Indeed $A^2+B^2+i[A,B]=T^*T=X^2=(R-K)^2$; substituting $K^2\le dK$ gives (1).

We use the following elementary estimates, valid even without eigenvectors. If $U,V$ are bounded self-adjoint and $V^2+i[U,V]\le \eta I$, $\eta\ge0$, then $\|V\|^2\le\eta$. Take approximate unit eigenvectors of $V$ for a spectral point of largest absolute magnitude; the commutator expectation tends to zero, proving the assertion.

If $H_0\ge k I$, $k>0$, define the positive linear map

$$L(Z)=\int_0^\infty e^{-tH_0} Z e^{-tH_0}\,dt.$$

This norm-convergent integral inverts $Z\mapsto H_0Z+ZH_0$, and $L(I)=(2H_0)^{-1}$. If $V=V^*$, write $C=L(V)$. Integrating the positive block Gram matrix of $[V e^{-tH_0}, e^{-tH_0}]$ and taking its Schur complement shows $L(V^2)\ge 2 C H_0 C\ge 2k C^2$. For $U$ commuting with $H_0$, $L([U,V])=[U,C]$.

Assume $d>4\varepsilon/3$, and choose any spectral projection $E$ of $P$ supported in a band $[a,4a]$, with $a\ge3d/4>\varepsilon$. Both $P$ and $A$ reduce $E$; compression to the range of $E$ (subscript $E$) of (1) yields

$$H_E K_E+K_E H_E+W+i[A_E,V]\le\eta I_E,\quad W=(B^2)_E,\ V=B_E,\quad \eta=9\varepsilon a.$$

Here $W\ge V^2$ by the exact identity $W-V^2=EB(I-E)BE$ restricted to the range of $E$. Also $H_E\ge k I_E$ for $k=a/3$, $\|H_E\|\le5a$, $\|A_E\|\le4a$, and $K_E\ge0$.

Apply $L$ with $H_0=H_E$. Then $K_E+L(W)+i[A_E,C]\le\eta/(2k) I_E$ and $L(W)\ge2kC^2$. Dropping $K_E$ and multiplying by $2k$ gives the squared criterion for $2kC$; hence $\|C\|\le \sqrt{\eta}/(2k)=(9/2)\sqrt{\varepsilon/a}$.

Since both $K_E$ and $L(W)$ are positive, each has norm at most $\eta/(2k)+2\|A_E\|\|C\|\le(27/2)\varepsilon+36\sqrt{\varepsilon a}<64\sqrt{\varepsilon a}$. Finally $W=H_E L(W)+L(W)H_E$ and $V=H_EC+CH_E$. This gives the three estimates

$$\|K_E\|\le64\sqrt{\varepsilon a},\quad \|B_E\|\le64\sqrt{\varepsilon a},\quad \|(B^2)_E\|\le640\sqrt{\varepsilon}\,a^{3/2}. \tag{2}$$

The important third estimate is for the **actual** square, not merely $B_E^2$. No sign restriction was imposed on $A_E$, and the same bounds hold for arbitrary unions of spectral subsets lying in one such band.

## 2. Global positive defect and low band

If $d\le4\varepsilon/3$, the exact expansion before (1) gives

$$B^2+i[A,B]=K^2-RK-KR+2\varepsilon P+\varepsilon^2 I\le (d^2+2\|R\|d+3\varepsilon)I \le 11\varepsilon I.$$

Thus $\|B\|\le\sqrt{11\varepsilon}$ and $\|X-P\|\le d+\varepsilon$; this branch is finished.

Otherwise put $a_0=3d/4$. Take the low spectral projection $E_*=\mathbf1_{[0,a_0)}(P)$ and all nonempty consecutive dyadic bands $E_j=\mathbf1_{[a_j,2a_j)}(P)$, $a_j=2^j a_0$, $j\ge0$, $a_j\le1$. The half-open intervals cover the entire spectrum including an atom exactly at a boundary. If $a_0>1$, there are no high bands and $E_*=I$; the bound below remains valid. There are finitely many bands. For a finite orthogonal partition $(E_i)$ and a positive operator $M$, $\|M\|=\|M^{1/2}\|^2$ and Cauchy–Schwarz give

$$\|M\|\le\sum_i\|E_i M E_i\|,\qquad \|E_i M E_j\|\le \sqrt{\|E_i M E_i\|\,\|E_j M E_j\|}. \tag{3}$$

Indeed $\|M^{1/2}\sum_i E_i x\|\le\sum_i\|M^{1/2}E_i\|\|E_i x\|$. The cross-block bound follows by factoring through $M^{1/2}$.

In particular, since $K\le P+\varepsilon I$ on the low block and (2) holds on every high block,

$$d\le 3d/4+\varepsilon+64\sqrt{\varepsilon}\sum_j\sqrt{a_j}\le 3d/4+\varepsilon+256\sqrt{\varepsilon}.$$

The last geometric sum is less than $4$ because its largest term is at most $1$. Therefore $d\le1028\sqrt{\varepsilon}$. In every branch, $\|X-P\|\le d+\varepsilon\le1031\sqrt\varepsilon$.

For the physical low column, $\|TE_*\|=\|XE_*\|$ follows exactly from $T^*T=X^2$. Thus

$$\|BE_*\|\le\|TE_*\|+\|AE_*\|\le 2a_0+\varepsilon+d\le 2572\sqrt{\varepsilon}. \tag{4}$$

The same bound holds for the corresponding row since $B=B^*$. Removing the low row and column costs at most $2\|BE_*\|$ in norm, by writing $B-(I-E_*)B(I-E_*)=BE_*+E_*B(I-E_*)$.

## 3. All separated physical blocks: summation without dimension or logarithmic loss

On high bands, diagonal blocks satisfy (2). For two adjacent bands their union lies in $[a_j,4a_j]$ with smaller scale $a_j$, so the second bound of (2) controls their off-diagonal block $E_{j+1}B E_j$ by $64\sqrt{\varepsilon a_j}$. Summing diagonals and both orientations of adjacent blocks costs at most $768\sqrt{\varepsilon}$.

For $i\ge j+2$ the scales satisfy $a_i\ge4a_j$. Write $k_i=\|K_{E_i}\|$, $w_i=\|(B^2)_{E_i}\|$. The exact unshifted expansion, restricted between distinct bands, gives

$$ i_{\rm unit}(A_i B_{ij}-B_{ij} A_j)=(K^2)_{ij}- (R_i K_{ij}+K_{ij} R_j)-(B^2)_{ij}. \tag{5}$$

Here $i_{\rm unit}=\sqrt{-1}$, not the band index. By (3) and $K^2\le dK$, the norm of the right side is at most

$$(d+3a_i+3a_j)\sqrt{k_i k_j}+\sqrt{w_i w_j}\le 6a_i\sqrt{k_i k_j}+\sqrt{w_i w_j}.$$

For the last inequality use $d\le4a_i/3$, $a_j\le a_i/4$, and $\varepsilon\le a_j$. Restrict the high row $E_i$ to its positive $A$-spectrum and its negative $A$-spectrum separately. On the first part $A_i\ge a_i I$, while $A_j\le (a_i/2)I$; on the second, the negated operators satisfy the same ordering. The inverse of the separated Sylvester map on either part has operator-norm bound $2/a_i$: the exact solution for $A_i Z-ZA_j=Y$ is $\int_0^\infty e^{-tA_i}Y e^{tA_j}dt$ in the first case, and the same formula with both signs reversed (including negating $Y$) in the second. Combining the two parts by the triangle inequality gives bound $4/a_i$. This is only an analytic identity, not an algorithm for solving Sylvester equations.

Substitute the two actual positive block estimates in (2) to find

$$\|B_{ij}\|\le 1536\sqrt{\varepsilon}(a_i a_j)^{1/4}+2560\sqrt{\varepsilon}\,a_i^{-1/4}a_j^{3/4}\le4096\sqrt{\varepsilon}(a_i a_j)^{1/4}.$$

The same bound holds for $B_{ji}=B_{ij}^*$. The full sum over both orientations of all nonadjacent pairs is at most $4096\sqrt{\varepsilon}(\sum_j a_j^{1/4})^2<4096\cdot49\sqrt{\varepsilon}$.
Indeed $\sum_j a_j^{1/4}\le(1-2^{-1/4})^{-1}<7$. Together with (4) and the near blocks this is less than $2^{18}\sqrt\varepsilon$. The dimension, the number of bands, a minimum positive spectral magnitude and the two signs of $A$ have all disappeared.

## 4. Sharpness and homogeneous conclusion

Undo scaling to get $\|B\|\le2^{18}\sqrt{\varepsilon\|T\|}$. If $\varepsilon=0$ let positive errors decrease to zero; if $\varepsilon\ge\|T\|$ the trivial inequality $\|B\|\le\|T\|$ suffices. The zero operator is immediate. The distance identity follows because for every self-adjoint $S$, the imaginary part of $T-S$ has norm $\|B\|\le\|T-S\|$, with equality achieved at $S=A$. The smallest nonnegative error $e$ is precisely the positive-part norm. The bound also proves that the positive part cannot be smaller than $2^{-36}\operatorname{dist}(T,\mathrm{SA})^2/\|T\|$ (for nonzero $T$).

Already in dimension one take $\|T\|=1$, $T=\cos\theta+i\sin\theta$ with $0<\theta<\pi/2$. The exact one-sided error is $e=1-\cos\theta$, and $\|B\|^2=2e-e^2$. Thus no exponent larger than $1/2$ is possible even in this scalar subclass; the exponent of the global theorem is sharp. The best universal numerical constant is not determined.

## Reproduction

The exact verifier exercises actual rational and Gaussian-rational matrices $T=A+iB$ whose modulus is computed using exact 2-by-2 polar identities or sign-polar constructions, including mixed signs, widely separated scales and noncommutation. It also checks actual positive-block, Sylvester, physical compression and separated-block identities on dense rational conjugations, plus the dyadic geometric budgets and scalar sharpness. Independent exact replays reproduced all 18,298 controls byte-for-byte; the proof was independently reviewed. Finite controls are not substituted for the proof.
