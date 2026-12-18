# A sharp obstruction for grouped 9 by 9 multiplication

**Theorem.** Fix the binary 63-product outer scheme in [seed.json](seed.json).
Form a binary 9 by 9 scheme by using **any** correct inner scheme in each of
its 34 equal-first-factor groups, as defined below. If the resulting individual
factors lift to a 9 by 9 matrix multiplication identity modulo 4 with the same
product count, that count is at least **486**. This bound is attained.

In particular this rules out a lift of every 482, 483, 484 or 485 product
scheme of this form. In a lift, every coefficient of every factor may change
by any multiple of two, even at zero entries. No inner structure, symmetry,
sparsity or shared factors need survive modulo 4.

This is a restricted result. Other binary outer schemes, changes that mix
different groups, extra products outside the construction, and rational
algorithms with even denominators remain possible. There is no lower bound
of 486 here for unrestricted 9 by 9 multiplication. The obstruction applies
to lifts over the integers and rationals with odd denominators by reduction
modulo 4.

## Check the proof

Run from the parent directory with Python 3.11 or later. No third-party
packages or network access are needed.

```sh
python3 obstruction/transfer.py
python3 obstruction/verify.py
```

The first command checks the only seed-specific linear implication in the
theorem. The second checks a separate, smaller obstruction for the outer
scheme alone. The remainder of the proof uses dimensions of vector spaces
and the known binary rank bound for 2 by 3 times 3 by 3 multiplication.

The seed is a reduction of [Andrew Perminov's 63-product integer scheme](https://github.com/dronperminov/FastMatrixMultiplication/blob/b764e5cabd3f215af00368b3f06a16319b82cae9/schemes/results/ZT/3x3x9_m63_ZT.json).
Each row is stored as the unsigned integer with bit j equal to coordinate j.
See [LICENSE.Perminov](LICENSE.Perminov). Optionally pass the original file
to either command with `--upstream path/to/3x3x9_m63_ZT.json` to check its
hash and all the reduced coordinates.

## Grouped construction

Use the trace convention. With row-major coordinates the outer tensor is

\[
 T = \sum_{i,j=0}^2\sum_{k=0}^8
 e_{3i+j}\otimes e_{9j+k}\otimes e_{3k+i}.
\]

The seed gives \(T=\sum_l u_l\otimes v_l\otimes w_l\) over the binary field.
Partition its products by equality of \(u_l\). There are six singletons,
27 pairs and one triple. In each group \(G\) of size \(r\), in increasing
zero-based product order, write \(u\) for its common first factor and
\(v_j,w_i\) for the other factors. All nonzero combinations of the V
rows in each group give 94 distinct, nonzero words across the groups.
The same is true on W. The check is exhaustive.

Replace each entry of the first input by an \(m\times n\) block. The second
input has \(n\times1\) blocks, and the third has \(1\times m\) blocks.
This gives format \(\langle 3m,3n,9\rangle\). The case of interest is
\(m=n=3\). For each group take an arbitrary binary scheme for
\(\langle m,n,r\rangle\), with factors \(a_l,b_l,c_l\) of shapes
\((m,n),(n,r),(r,m)\). Use its products

\[
 u\otimes a_l,\qquad
 \sum_j v_j\otimes b_l[:,j],\qquad
 \sum_i w_i\otimes c_l[i,:].
\]

Coordinates are reordered to the usual row-major order. The inner trace
identity contracts the indices i and j, giving exactly the contribution of
the original outer group. Independent changes of basis on the r columns
and dual changes on the r rows are allowed, since they can be absorbed in
the inner scheme.

This class is closed under ordinary flips between nonzero products sharing
one binary factor. Products in different groups cannot share a factor.
The first factors lie on distinct outer lines tensored with a common space,
and the second and third lie in pairwise disjoint outer subspaces tensored
with common spaces. Within a group the three embeddings are injective, so
a flip is an inner flip. This also covers any sequence of such flips and
within-group reductions. Global invertible changes of the three matrix
index bases, term permutations, cyclic rotations and reflected transposes
preserve liftability. An invertible binary basis matrix has an invertible
lift modulo 4 since its determinant is odd.

## What a lift would imply

Let \(F=\mathbb F_2^{m\times n}\), of dimension \(d=mn\). For a group of
width r define \(L_r\) as the span of the rank-one matrices with blocks

\[
 (H_l)_{ij}=c_l[i,:]^{\mathsf T}\, b_l[:,j]^{\mathsf T}\in F.
\]

The outer block rows are indexed by W and the columns by V. If this group
uses \(R_r\) products then \(\dim L_r\le R_r\). By correctness of its inner
scheme \(I_r\otimes F\subseteq L_r\), since the coefficient of each
first-input entry gives one such matrix unit on every diagonal block.

Single out the triple \(G_3=(11,36,58)\) and the pair \(G_2=(12,39)\).
Below, \(L_3,L_2,R_3,R_2\) refer to those two groups alone. All other
groups will be relaxed.

**Transfer implication.** For every \(f\in F\) there are \(s,t\in F\)
such that

\[
 \begin{pmatrix}s&0\\0&0\end{pmatrix},
 \quad\begin{pmatrix}t&t\\0&0\end{pmatrix}\in L_2,
 \qquad
 \operatorname{diag}(f,f+s,0),
 \quad\operatorname{diag}(t,f+t,0)\in L_3.                 \tag{1}
\]

Here is the reduction to binary linear algebra. Lift the outer vectors to
their integer entries 0 and 1 and set

\[
 e=\left(\sum_l u_l\otimes v_l\otimes w_l-T\right)/2\pmod2.
\]

All 6,561 outer coefficients have the right parity. The carry e has 815
nonzero entries. Choose the integer baseline for the **expanded** factors
using the displayed grouped formulas over the integers, with 0/1 inner
entries. This is a lift of the prescribed binary factors even if some
integer coordinates are larger than one. Any other lift is the baseline
plus twice arbitrary corrections. In the product expansion modulo 4, only
the linear terms in the corrections survive after subtracting the baseline
and dividing by two modulo 2.

Fix a first-input inner coordinate \((a,b)\) and retain the inner indices
on W and V as matrix coordinates. The outer carry contributes
\(e\otimes f\), where \(f=E_{ab}\). The discrepancy of each inner integer
scheme from its target is even. Upon division by two its contribution has
outer factors \(u\otimes v_j\otimes w_i\) in that group. We may therefore
discard it, along with all second- and third-factor corrections, by working
modulo the following common outer columns with arbitrary inner coefficients.

* For each outer product take \(u_l\otimes e_b\otimes w_l\) and
  \(u_l\otimes v_l\otimes e_c\) for all 27 choices on each free axis.
* Outside the two special groups allow every
  \(e_a\otimes v_j\otimes w_i\) with i and j in the same group.
* In each special group allow
  \(e_a\otimes\sum_i v_i\otimes w_i\).

The last step reflects \(I_r\otimes F\subseteq L_r\). Corrections to the
first factor of a special group give, for each outer index a, a matrix
\(H_a\in L_r\) since the coefficients multiply the corresponding
\(H_l\). Normalize its last diagonal block to zero by subtracting an
identity-block matrix. Thus, modulo the common columns, the sum of

\[
 \sum_{r=2,3}\sum_{a=0}^8\sum_{i,j=0}^{r-1}
  (e_a\otimes v_j\otimes w_i)\otimes(H_a^{(r)})_{ij}
 \quad\text{and}\quad e\otimes f
\]

vanishes. This necessary condition is linear, so it holds for every f
by combining the conditions on matrix units.

The script [transfer.py](transfer.py) checks this condition one inner
coordinate at a time. The 4,410 common columns have rank 4,070. The 72
triple and 27 pair columns, together with e, raise the rank to 4,153.
The kernel on these 100 labeled columns modulo the common span has
dimension 17. Gaussian elimination tracks all 17 independent relations.
For a mask h let \(H^{(r)}[h]\) be the sum of normalized \(H_a^{(r)}\)
over the set bits of h, numbered from zero. On **every** kernel generator,
the following identities hold with s and t read from the upper left entry
of the respective pair sum.

| Sum | Forced matrix |
| --- | --- |
| \(H^{(2)}[64]\) | \(\left(\begin{smallmatrix}s&0\\0&0\end{smallmatrix}\right)\) |
| \(H^{(2)}[264]\) | \(\left(\begin{smallmatrix}t&t\\0&0\end{smallmatrix}\right)\) |
| \(H^{(3)}[452]\) | \(\operatorname{diag}(f,f+s,0)\) |
| \(H^{(3)}[510]\) | \(\operatorname{diag}(t,f+t,0)\) |

All entries depend linearly on the kernel vector, so the identities apply
to the full kernel and then to F-valued coefficients. This proves (1).

## Counting dimensions

Let S and U be the subspaces of possible upper left entries in the first
and second pair matrices of (1). Write \(s_0=\dim S\), \(t_0=\dim U\).
The two subspaces of pair matrices and \(I_2\otimes F\) are independent.
Therefore \(d+s_0+t_0\le R_2\). If equality held, every matrix in \(L_2\)
would be block upper triangular. Every rank-one generator would then
have at most one nonzero diagonal block. Both diagonal projections must
span F, so at least \(2d\) generators would be needed. Hence

\[
 s_0+t_0\le R_2-d-\mathbf1_{R_2<2d}.                     \tag{2}
\]

Set \(D=\{(x,y):\operatorname{diag}(x,y,0)\in L_3\}\).
The two maps \((x,y)\mapsto x\) and \((x,y)\mapsto x+y\) from D to F are
surjective by (1). On the subspace with \(x+y\in S\), x is still
surjective, so the kernel of the sum map has dimension at least
\(d-s_0\). On the subspace with \(x\in U\), the sum is still surjective,
so the kernel of the first map has dimension at least \(d-t_0\).
Thus \(\dim D\ge 2d-\min(s_0,t_0)\). Together with \(I_3\otimes F\)
this accounts for at least \(3d-\min(s_0,t_0)\) block-diagonal dimensions.

**Off-diagonal lemma.** If \(R_3<3d\), the projection of \(L_3\) onto its
off-diagonal blocks has dimension at least two. To see this, suppose the
dimension is at most one. Every rank-one generator with a nonzero
off-diagonal part has the same such part over the binary field. If that
part has no pair of nonzero opposite blocks, every generator has at most
one nonzero diagonal block. All three diagonal projections must span F,
requiring at least \(3d\) generators. Otherwise, write a generator as
\(xy^{\mathsf T}\) in block vectors. Opposite nonzero blocks
\(x_i y_j^{\mathsf T}\) and \(x_j y_i^{\mathsf T}\) determine all four
vectors uniquely over the binary field. The other off-diagonal blocks
then determine every remaining vector by pairing it with a known nonzero
one. All generators with that nonzero off-diagonal part are identical.
They cancel in every block-diagonal combination. The remaining generators
must span \(I_3\otimes F\), again requiring at least \(3d\) of them.

Combining this lemma with (2) gives the general necessary inequality

\[
 R_3\ge \min\left(3d,\ 3d+2-
 \left\lfloor\frac{R_2-d-\mathbf1_{R_2<2d}}2\right\rfloor\right).    \tag{3}
\]

For \(d=9\), a pair needs at least 15 products by
[Hopcroft and Kerr](https://doi.org/10.1137/0120004), also summarized by
[Wang, page 1](https://arxiv.org/pdf/2603.07280). Formula (3) requires
\(R_3\ge27\) for \(R_2=15\), and \(R_3\ge26\) for \(R_2=16\).
For larger pair counts the bound on their sum never decreases. Thus
\(R_2+R_3\ge42\). The other 26 pairs cost at least 15 each. Each of the
six singletons needs at least nine products by flattening. This proves
\(42+26\cdot15+6\cdot9=486\).

## Examples and sharpness

[recognize.py](recognize.py) checks a full input on 531,441 equations,
factors each first row as an outer row times a 3 by 3 inner row, extracts
all other inner factors by enumerating the small binary spans, and checks
all 34 inner identities independently.

```sh
python3 obstruction/recognize.py --integer path/to/9x9x9_m486_ZT.json
python3 obstruction/recognize.py --reflect path/to/9x9x9_m482_Z2.json
```

* [Perminov's integer 486 scheme](https://github.com/dronperminov/FastMatrixMultiplication/blob/b764e5cabd3f215af00368b3f06a16319b82cae9/schemes/results/ZT/9x9x9_m486_ZT.json)
  has SHA-256 `6f8ee5d7e89221d2a63c702c0e42444387644c70e08a905bebab172f1033a2b6`.
  It passes over the integers. Its reduction has group costs 9, 15 and
  27 for widths 1, 2 and 3. This attains the restricted lower bound.
* The binary 482 artifact on Flywheel node
  `ff5dbb3f-7e2a-420e-a560-30c9386d1ebb` has SHA-256
  `289e0118155272c16ebef7efa9f757cacabebac55d4849bfe51f69e53de6247a`.
  After the reflected transpose it has group costs 9, 15 and 23.
  Its individual non-liftability was already established there. The result
  here covers arbitrary inner schemes and the other counts below 486.

## Separate obstruction on the 63 outer products

For the outer scheme alone, no binary basis changes within the groups can
give a mod-4 lift that keeps even two of the triple's first factors
proportional by a unit. Such a unit can be absorbed into the second factor,
so assume equality. Lift the binary group changes by any invertible matrices
modulo 4 and their inverse transposes, preserving the baseline sum exactly.
The carry and the spans of second- and third-factor corrections stay fixed.

With equality in a pair of the triple, first-factor variations use only
the identity matrix and a rank-one projector \(pq^{\mathsf T}\) for the
remaining product. The distinguished pair similarly uses the identity and
one projector, now with no equality constraint. Each projector satisfies
\(p^{\mathsf T}q=1\). There are 28 possibilities for the triple and six for
the pair. Relax every other group as before. [verify.py](verify.py) checks
that for each of the 168 cases, a vector from
[witnesses.json](witnesses.json) is orthogonal to every allowed correction
column and has odd dot product with e. Witness coordinates use
\(729a+27b+c\). Removing any of the four supplied witnesses leaves at least
one case uncovered. The grouped-lift theorem above does not rely on these
four witnesses.
