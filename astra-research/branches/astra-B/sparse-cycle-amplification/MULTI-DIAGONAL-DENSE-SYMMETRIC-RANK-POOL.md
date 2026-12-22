# A faster deterministic dense bank via symmetric binary label matrices

This separate construction preserves the width-two ordinary exact
ordered gate model over every associative unital data ring.
For all dense outer sizes n≥1, it yields, as n→∞,
```text
 R(n,2,n) ≤ n^2left(1+2^{-(sqrt2-o(1))sqrt{log_2 n}} right).
```
The bound denotes an explicit circuit, not a practical timing
claim. Binary labels are only addresses; the ring for the data
can have any characteristic. A small explicit fixture on n=64
is described below and uses no probabilistic or asymptotic step.

## 1. Dense transfer rule from a bank of differences

Suppose dense row and column labels lie in a finite additive group G,
and S⊂G is a set of correction differences. For any difference T
having a subgroup U_T of cardinal k with T+(U_T\{0})⊆S, partition
the rows into its cosets and match each row A with column A+T.
Using the k+1 private gate tape, every off-diagonal pair of a group
has difference in S, irrespective of how U_T varies with T.
Literal H0,H1 values are shared for each of the |G||S| correction
coordinates. Shift families partition all dense outputs because
column−row is unique. Any bad differences can use classical
dot products. This gives
( |G|²(1+1/k)+2|G||S|+2|G||B| )
as a convenient upper bound if B is the set of bad differences.

## 2. Symmetric-matrix labels and small-rank difference bank

Let (G=Sym_m(F₂)),
(N=|G|=2^{m(m+1)/2}). Choose
(c=lceilsqrt{2m}ceil+1) (large m), and let S be the symmetric
matrices of rank ≤m−c. Declare as bad all S matrices and all
alternating matrices (zero diagonal). The latter are exactly
(2^{-m}N) labels. The size of S is at most (C,N·2^{-c(c+1)/2})
for an absolute C. Indeed every such matrix has a c-dimensional
radical, and for each candidate radical subspace there are
(2^{(m-c)(m-c+1)/2}) symmetric bilinear forms descending to the
quotient; the binary Gaussian binomial is bounded by
(C·2^{c(m-c)}). Multiplying overcounts harmlessly.
Thus both |S| and |B| are O(N·2^(-m)).

For a good T, its rank r is >m−c and its symmetric bilinear form
is nonalternating. By congruence write (T=P,mathrm{diag}(I_r,0)P^T).
For completeness, discard the radical by a complement, choose and
split a norm-one vector from the nonalternating nondegenerate form,
and continue until a possible alternating symplectic complement.
One previously split norm-one vector e and one hyperbolic pair u,v
can be replaced with e+u,e+v,e+u+v: these are pairwise orthogonal
norm-one vectors. Repeat until diagonalized. This proves the claimed
congruence for any rank nonalternating form over F₂.

Choose one binary linear code of length (L=m-c+1), minimum weight
≥c and dimension (tge m-O(sqrt mlog m)). A fully deterministic
choice exists: greedily choose columns of a parity-check matrix
with (r_0=lceil clog_2(2m)ceil+1) rows, each new column avoiding
all sums of ≤c−2 previous columns. The forbidden pool is at most
(sum_{j=0}^{c-2}binom{m}{j}<(2m)^c); this produces no nonzero
dependency of <c columns. Take its kernel. Pad codewords by zero
to m diagonal entries. Let U_T consist of (P,mathrm{diag}(d)P^T)
for those codewords d in the first L coordinates. This is an additive
2^t-element subgroup. A nonzero d toggles at least c ones of I_r, so
(T+P,mathrm{diag}(d)P^T) has rank (r-mathrm{wt}(d)≤m-c)
and lies in S, as required. All these are explicit deterministic
label operations.

The width-two price on N is thus
(N²(1+2^{-t}+O(2^{-m}))).
For arbitrary n, take m largest with
(2^{m(m+1)/2}≤n·2^{-2sqrt{log_2 n}}). Then
(m=sqrt{2log_2 n}-O(1)). Pad only outer blocks to the next
multiple of N as in MULTI-DIAGONAL-DENSE-COROLLARY.md. The relative
padding expense is (O(N/n)le O(2^{-2sqrt{log_2 n}})),
strictly smaller than the gate overhead. This yields the stated
constant in the stretched-exponential exponent. No width growth
or polynomial-thin leading constant is claimed in this note.

## 3. Exact small n=64 fixture

Use labels Sym_3(F₂), with N=64 and S all rank≤1 labels (zero plus
seven vv^T, |S|=8). Every T outside S is the missing point of an
affine 2-plane whose other three points all belong to S:

- Nonalternating rank3: express T as a sum of three independent
  symmetric rank-one terms, by the congruence proof above.
- Nonalternating rank2: express T as a sum of two independent
  symmetric rank-one terms, and include 0 as the third point.
- Alternating rank2: for independent u,v, write
  (T=uv^T+vu^T=uu^T+vv^T+(u+v)(u+v)^T).
  The remaining alternating rank is zero and already in S.

In each case four distinct labels sum to zero (the characteristic-2
plane criterion). For the 56 good differences the translation of
that plane by T is a dimension-two subgroup, so k=4. The tape uses
5×64×56/4=4480 private products. Charge two H products for all
64×8=512 correction pairs (1024 products). Every bad difference is
itself in S, therefore the intended output d=au+bv can be recovered
as (H_0+b(u+v)) from the already available (H_0=(a-b)u),
using one additional ordered gate rather than two. Total 6016 vs
the Hopcroft–Kerr formula 6176 (−160), same dense width-two size and
same ring model. This is a fixed comparator; no assertion of best
known rank for those dimensions over any particular field.

## 4. Replay and a distinct size 512 fixture

Run `PYTHONDONTWRITEBYTECODE=1 python3 replay_symmetric_rank_pool.py`.
The script checks every position of the finite affine planes by XOR,
independently of classification of bilinear forms. It verifies all
4096 final outputs of the n=64 fixture in M₂(Z), as well as all
256 ordered coefficient entries of the k=4 tape.

A second example uses all 3×3 binary matrices as additive labels,
N=512. Here S comprises the zero matrix and all rank-one matrices,
with |S|=50. Every target difference T has an affine 2-plane whose
three other points are in S. For rank3, put T in left-right rank
normal form and toggle its diagonal via the binary even-weight
length-3 code: each nonzero codeword leaves rank1. For rank2 use
the full binary length-2 code after rank normal form; every
nonzero codeword leaves rank at most one. For rank ≤1 use the
same dimension-two subspace of rank≤1 containing T (vary the
row functional and fix one column vector). Therefore there are
no bad differences, 5N²/4=327680 private products and 2N|S|=51200
bank products, total **378880**, versus Hopcroft–Kerr's **393472**.
The independent affine-plane enumeration and dense evaluation
verify all 262144 outputs on noncommutative M₂(Z) blocks. These
are comparisons to the stated HK formula, not unrestricted
finite-size world record claims.
