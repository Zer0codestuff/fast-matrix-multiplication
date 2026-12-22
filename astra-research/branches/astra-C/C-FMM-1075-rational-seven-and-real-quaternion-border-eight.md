# C1075. Rational seven-product quaternion restriction, and real border ranks 7 and 8

The following three claims concern real quaternion multiplication, not the split $2\times2$ matrix multiplication tensor over $\mathbb R$:

1. Multiplication $\mathbb H\times\operatorname{Im}\mathbb H\to\mathbb H$ has an explicit, tiny **rational exact seven-term formula** (below). This also gives a rational exact seven-term formula for Jain's $\tau=(I,L_i,L_j)$, for which the cited recent result certified exact real rank seven numerically plus rational Krawczyk verification, but did not give closed-form rational factors.
2. C1074's real-border-six lower transfers by compact border substitution to **real Euclidean border rank 7** for these restrictions and **8** for full $\mathbb H$ multiplication. The ordinary full upper 8 is classical Howell–Lafon. The complex full border rank is 7, because $\mathbb H\otimes_\mathbb R\mathbb C\simeq M_2(\mathbb C)$ and matrix multiplication has border rank 7. These border consequences depend on the separate C1074 proof.
3. At this explicit rational restriction formula the 48×77 real Jacobian has a nonzero 48×48 minor ($-5824/27$), so an open rank-at-most-seven neighborhood exists. Together with the real border lower it gives an open rank-seven neighborhood around the restriction.

## Rational exact factors

Use $x=(s,u_1,u_2,u_3)$, $y=(0,v_1,v_2,v_3)$, short coordinates $A=(s,u_3,-u_2,u_1)$, and output coordinates $(-\mathrm{Re},i,j,k)$. The output is $(u\cdot v,\;s v+u\times v)$. Read the purely imaginary output in $(B,C)$ order, so its four slice matrices are exactly those of C1074.

For each pair $(j,k)$ use the following parameters $(r,\lambda,d,\sigma)$, where $r$ is its short-coordinate index, counted from 0, and $e_r$ is the corresponding short basis vector:
$$
\begin{array}{c|c|c|c|c}
(j,k)&r&\lambda&d&\sigma\\\hline
(1,2)&1&1/2&2/3&1\\
(2,3)&3&1/2&2/3&1\\
(1,3)&2&2&-1/6&-1
\end{array}
$$
For each $\delta=\pm1$ use one product with short factor $d e_0-(\delta/(2\lambda))e_r$, second factor $e_j+\delta\lambda e_k$, and output factor
$$
     \bigl(\sigma(1+\delta\lambda),\ e_j-\delta\lambda e_k\bigr).
$$
The seventh product has short factor $(-5/3,1,-1,1)$, second factor $(1,1,1)$, and only the scalar output. Six bottom dyads give exactly the three skew generators and the identity by pair sums/differences. Their scalar part has the desired off-pair coordinate in each skew row after the extra product: in row $r$ the pair contributes $-\sigma(e_j+e_k)$, so adding $\sigma(e_j+e_k+e_\ell)$ leaves $\sigma e_\ell$; sign matches $u\cdot v$. In the scalar short row the first six top contributions equal $(5/3,5/3,5/3)$ and the seventh subtracts them.

For $q$ in $\operatorname{span}(1,i,j)$, set $R=\bar Y(\bar q k)$, where $\bar q k$ is imaginary; then $\overline{R(-k)}=qY$. These are only signed coordinate permutations around the seven-product tape. The independent exact-rational replay fmm_C1075_real_quaternion_restricted_seven.py checks all 48 original and 48 Jain-order coefficients, JSON SHA256 bae71892cd48873868f83d42afa7baffb8b60fdc8af4bb39153bfed170be60a9. C1076 also checks the stated Jacobian minor (initial digest f23f572e…).

## Border substitution over the real field

Given a sequence of real rank-at-most-$r$ tensors of format $4\times4\times4$ tending to real quaternion multiplication, choose one nonzero rank-one term's second factor and a **different** term's output factor. Take their projective lines as two varying cuts, normalize their vectors and take a converging subsequence on compact projective spaces. The input cut is restriction to $b_\varepsilon^\perp$ for the vector representing the input functional; the output cut is quotient by $c_\varepsilon$ (equivalently orthogonal projection to its complement). Frames for these cuts can be chosen continuously on a subchart at the respective limits. Each transformed approximant uses at most $r-2$ terms, even if its discarded coefficients diverge: each specified term is killed exactly by one cut. The target becomes restriction to $b^\perp$ and quotient by nonzero $c$.

All such cuts of the quaternion multiplication tensor are equivalent to $\mathbb H\times\operatorname{Im}\mathbb H\to\mathbb H/\mathbb R1$. Indeed $Y=b y$ takes imaginary quaternions onto $b^\perp$ (left multiplication scales the Euclidean scalar product by the positive norm squared of $b$), and $X=c x b^{-1}$ gives $XY=cxy$. Left division by $c$ on the output thus sends its removed line to $\mathbb R1$. The cut multiplication tensor is C1074, whose real border rank is 6. Hence $r\ge8$. No complex quotient or identifications of coincident term positions have entered the proof.

For the restriction $\mathbb H\times\operatorname{Im}\mathbb H\to\mathbb H$, it suffices to cut the output at one term line $c$ in a rank-$r$ real approximating sequence. Left multiplication by $c$ on the unrestricted input and output identifies the limiting cut with C1074; thus $r\ge7$. This also works for Jain's equivalent hyperplane restriction. Ordinary ranks over $\mathbb Q$ of the displayed formulas match their real lower bounds.

## Literature scope

- [Howell–Lafon, *The complexity of the quaternion product*](https://ecommons.cornell.edu/entities/publication/a2b2f863-aacb-446c-a545-7822a06827a7) supplies the eight-product upper, classical for full ordinary rank. [Lysikov, 2012](https://arxiv.org/abs/1206.5501) addresses ordinary bilinear rank 8 for nonsplit quaternions over fields of characteristic different from 2; it is not cited as a real-border argument.
- [Jain, *Bounds on the real tensor rank of octonion multiplication*](https://arxiv.org/abs/2608.16649), pp. 4–7, gives ordinary real rank 7 for precisely $\tau$, with a rigorously certified real numerical upper and no explicit rational factors. The rational seven-step factorization and the Euclidean-border lower here are separate from his ordinary pencil bounds (ordinary pencil rank bounds cannot be naively passed to real limits with repeated complex eigenvalues).
- The consulted sources confirm the ordinary ranks. I did not locate the above real-border statements in them or in the targeted primary search; do not make a priority claim without review. The type distinction is Euclidean closure over $\mathbb R$, not Zariski closure of real points, which would give the complex secular behavior.
