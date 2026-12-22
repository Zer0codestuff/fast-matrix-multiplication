# A1716 — Independent fixed-factor crossing buffers cannot shorten the six glues

Scope: A1705's six rank-24–25 characteristic-zero ordinary subtotals T+E. Any hypothetical width≤24 must contain a coupled crossing buffer: the genuinely crossing products cannot be partitioned into nonempty groups each having zero mixed projection in aggregate and sharing a full factor in some mode within the group. The theorem permits arbitrary group sizes and gauges. In particular two independently canceling crossing pairs, held on distinct shared axes, cannot give 24 even if the required shared banks of T can be exposed. A four-crossing configuration that is not of this type remains open.

## Matrix lemma with a scalar interface

Let (M=M_S+M_E) be a matrix on row/column spaces obtained by gluing pure spaces along one shared row line a and one shared column line b. Thus the S-exclusive × E-exclusive and E-exclusive × S-exclusive blocks are zero. Suppose (\operatorname{rank}M=\operatorname{rank}M_S=r\), and the E-exclusive × E-exclusive corner of M_E is nonzero. Then for some nonzero scalar s,
```
rank(M_S - s a b^T) = r - 1.
```
In particular M_S admits a minimum factorization with one factor exactly the nonzero shared dyad (s a b^T).

Proof: choose a maximal invertible minor in the S-exclusive × S-exclusive corner, of size j, and take its Schur complement. This preserves the E-exclusive corner and all mixed-exclusive zero blocks. The residual S corner is zero and only its S-to-shared and shared-to-S arrows u,v, and its shared scalar, may remain. The residual rank in both the whole matrix and the S part is r−j≤2.
* If r−j=0 the E corner must vanish.
* If r−j=1 and either arrow is nonzero, its row or column forces every E-exclusive × E-exclusive entry to zero by rank one. Thus both arrows must vanish and the residual S scalar s must be nonzero.
* If r−j=2, both arrows must be nonzero. Take a residual 2×2 pivot (\left[\begin{smallmatrix}0&u_0\\v_0&*\end{smallmatrix}\right]) using one S-exclusive row/column and the shared row/column. The E-exclusive rows meet this pivot at (0,w), its E-exclusive columns at (0,z)ᵀ. The shared/shared entry of the inverse pivot is zero, so all E-exclusive corner entries are zero by saturation.

Only the middle scalar case can occur. Subtracting s at the shared entry drops the residual rank by one. The pivot elimination fixes the shared row and column vectors as geometric vectors (only pivot rows/columns are used for their elimination), so it is exactly the claimed rank-one subtraction in the original coordinates.

## Apply to any partition into mixed-free fixed-factor groups

Write r_i for the number of crossing terms in group i and X_i for its sum. If its common full factor is not shared, the analysis of A1713 "Any common full factor" replaces it by at most r_i noncrossing terms (or fewer if appropriate). After these replacements each remaining group X_i is a mixed-free matrix (M_i) tensored with a shared line in its held mode. Let (R=\sum r_i). Split (X_i=X_{i,S}+X_{i,E}) by projecting onto S and taking the pure E remainder. Their split is freely adjustable by the shared cube. Initially (\mathrm{rank}(X_{i,S})≤r_i) by projection. If every E contribution is scalar cube, all groups can already be replaced by pure S. Otherwise one group has a nonconstant E polynomial in the interface projection choices, so tune its split to absorb the actual overall cube ambiguity. This is the multiaffine projection lemma of A1713 applied to that group; none of the rank budgets changes.

Let t,e,u count pure S terms, pure E terms, and other one-leg bridges. The S matrix part of group i has rank s_i≤r_i. Put \(D=\sum_i(r_i-s_i)\) and call a group *saturated* if s_i=r_i. We have \(t+u+R-D\ge21\). Let m be the number of distinct held modes with a non-one-leg E correction. These are precisely the groups with a nonzero E-exclusive × E-exclusive corner, since a matrix in a shared plane with zero such corner is a sum of the two allowed one-leg shifts. Let q be the number of such groups (so q≥m). At least q−D of these groups are saturated. By the matrix lemma a saturated one has a minimum S decomposition with a nonzero shared cube. All these shared cubes in the S-side proof of T can be combined into at most one, saving at least \(q-D-1\) terms if that is positive. Scalar reallocations above do not affect the corner test, and the rank deficits are measured *after* them.

If m≤1, the robust rank-four lemma of A1711 gives e≥4, already impossible below 25. If m=2, project those two modes along their respective shared lines. This kills the whole two-plane correction and all arbitrary one-leg shifts. The remaining E quotient has exact rank three in every case:
* B,C projected: \((x+p-a)yc-a zc+(q-p)zd\) has three independent A vectors and three independent paired dyads.
* A,B projected: \((x+p)y(c+l)+(q-p)zd-p(y+z)l\) has three independent C vectors and paired dyads.
* A,C projected: \((x+p)yc+(q-p)zd+pbd\) has three independent B vectors and paired dyads.
Independence proves lower bounds by flattening; the displayed expressions give upper bounds. Thus e≥3 and a width≤24 formula implies D=0. There are at least two saturated groups with E-exclusive corners; merging the two collinear cubes lowers the resulting T formula to at most 20 terms. Contradiction.

If m=3, project all three shared lines. The quotient is exactly \((x+p)yc+(q-p)zd\), of rank two. Thus e≥2 and D≤1. At least q−D≥2 groups with a nonzero E corner are saturated now. Combining their cubes gives a formula for T of width at most
\[
 (24-e-D) - (q-D-1)=25-e-q\le20,
\]
again impossible. This covers all m. The theorem does not say that all genuinely crossing products admit such a partition; that is the substantive remaining possibility. In particular any width-24 formula with exactly four crossing products must use an irreducible crossing block: it cannot be two independently mixed-free pairs, because each such pair automatically has a common full factor by proportionality in one cancelling mixed projection.

## Exact secondary observations

A1714 ran a bounded exact flip and contact search on each of the 12 second-shared-ray quotients T/a or T/b in eight equivalent T seeds (three distinct quotient classes per job), finding width 20 only. This is an exploratory result, not a rank-20 theorem and no 19-quotient lift is claimed. A1715 independently enumerates the r=4 color-support patterns with one full independent mode: 9,016 ordered labels, 4,098 split into two independently cancelling pairs (closed above), 4,918 are connected (114 orbits), with more than just the separated rank-two buffers to study. Its count imposes only necessary support conditions, not feasibility over Q or C.

## Independent rank-factorization proof of the matrix lemma

Alternatively take a full rank factorization of M of inner dimension r and restrict it to the S rows and columns, giving (M_S=P Q) with both factors of rank r by saturation. An E-exclusive row of the global left factor times Q has support only on the shared S column b, by the zero mixed block. Since Q has full row rank, any nonzero such left-factor row is a nonzero multiple of one vector (v^T) satisfying (v^TQ=b^T). Similarly any nonzero E-exclusive column of the global right factor is a multiple of (u) satisfying (Pu=a). A nonzero E-exclusive corner implies both vectors exist and (v^Tu\ne0). Then (M_S-Pu v^TQ/(v^T u)=P(I-u v^T/(v^Tu))Q) has exact rank r−1. This is equivalent to the claimed subtraction and does not use a pivot-unfolding argument.

A1717 separately checks the three two-line quotient marginals and the triple-line quotient by exact flattening. It also checks the alternative factorization calculation on 254 saturated exact integer cases of ranks 1–4, as falsification evidence rather than the proof.

Independent A1717 output SHA-256 `89b3866e22d9ea39438ae1eb6dbbfa5bd1f33a4db5ddd1546564b561a9ad571e`.
