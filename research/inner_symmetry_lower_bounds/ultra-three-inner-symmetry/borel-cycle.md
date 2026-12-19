# Common flag symmetry for trace cycles has sharp rate q^(kn)

Write `B_n(q)` for the invertible upper triangular matrices over the native finite field F_q. The **same** element acts by conjugation on every factor of the k-linear trace tensor

    T_k(A_1,...,A_k) = tr(A_1 A_2 ... A_k),  k >= 2.

Coefficient matrices transform by this action as well, using the trace pairing. Let R be the least number of reduced, nonzero projective term lines in an exact formula under this action. The term lines must form an invariant set; their nonzero weights can vary freely. For fixed k, native q>=3 and n>=max(4,k+1),

    q^[k(n-2 ceil(k/2))] <= R <= O_k(n^k q^[kn+C_k])

for some constant C_k independent of n,q. Thus **log_q R = kn+O_k(1+log_q n)**. The lower bound needs only a two-step unipotent shear subgroup; the upper bound works for the full triangular group. In particular ordinary square matrix multiplication (k=3) has sharp rate q^(3n), even though the full common GL action has [rate q^(4n)](common-linear.md). No unrestricted multiplication rank or literature-priority claim is made. Over the native binary field no such active support exists for n>=4; over any coefficient extension of F_2 the lower bound still holds and the exponent kn is attained if the extension is nontrivial.

## The shear subgroup and its projective stabilizers

Set h=floor(k/2), d=ceil(k/2), and split the flag basis into successive blocks L,M,H of dimensions d,N=n-2d,d. Use the subgroup of matrices

    g = [ I  X  Z ; 0  I  Y ; 0  0  I ].

It has q^(2dN+d²) elements. If it stabilizes a product line, it stabilizes its individual factor lines. Its scalars on those lines are trivial: a p-group has no nontrivial characters into the multiplicative group of any field of characteristic p. Thus the projective stabilizer is given by the linear equations `gA_i=A_i g`, with A_i the actual coefficient matrices. For Z=0 they include

    Y (A_i)_HL = 0,       (A_i)_HL X = 0,
    X (A_i)_MM = (A_i)_LL X,        (A_i)_MM Y = Y (A_i)_HH.       (1)

Let a be the dimension of the joint image of the HL blocks and b the dimension of their joint row span. The first two equations leave at most (2d-a-b)N dimensions when Z=0. Allowing Z adds at most d² dimensions, so an orbit has size at least q^[(a+b)N]. More generally a term orbit smaller than q^(kN) would have a space of commuting solutions with Z=0 of dimension strictly greater than (2d-k)N. These dimension arguments also hold over any coefficient extension of F_q: the native shear kernel spans an extension-linear space of the same dimension, which is contained in the solution space over the extension.

## The alternating chart: even length

For k=2h, arrange the trace slots as `D_1,F_1,...,D_h,F_h`, where D_j is projected to the LH block and F_j to HL. Fix an ordered basis x_1,...,x_h in L, and a_1,...,a_h in H. In each D_j fix the coefficient coordinate (x_j,a_j). Alternate (using determinants, not averaged antisymmetrizers) across the h H-row coordinates of all F slots and likewise across their h L-column coordinates in the listed bases. This linear functional kills every product line with a<h or b<h. Its value on the cyclic permutation tensor is ±1: coefficient entries on T_k satisfy column label in each slot = row label in the next slot, cyclically. The fixed D_j entries determine the sole surviving assignment, F_j=(a_j,x_(j+1)) with cyclic indexing. At least one active term therefore has orbit size >=q^(2hN).

## Odd length: a scalar cancellation between two exterior charts

For k=2h+1 append a final slot C to the preceding list. Extend the chosen low and high bases by the extra vectors y and z. Define two linear functionals, both fixing D_j=(x_j,a_j):

* `f_L`: wedge the F-slot rows against the list (a_1,...,a_h); wedge the columns of (F_1,...,F_h,C) against (x_1,...,x_h,y), and fix the C row at y.
* `f_H`: wedge the rows of (F_1,...,F_h,C) against (a_1,...,a_h,z); wedge the F-slot columns against (x_1,...,x_h), and fix the C column at z.

They agree on every tensor with C=I: the appended fixed final position in the relevant determinant deletes itself with positive sign. On T_k, f_L equals ±1, from the unique assignment in which F_h has column y and C has column x_1. f_H is zero, because the column of F_h cannot equal a row from H in C. The difference f_L-f_H thus does not vanish on T_k. As before a term with a<h or b<h is killed by both functionals (the F slots already have h columns/rows to alternate).

Suppose a term with a,b>=h has orbit smaller than q^(kN). Its commuting (X,Y) kernel at Z=0 has dimension >N. Consequently a=b=h, since otherwise the first two equations of (1) allow dimension <=N. Let e span the common kernel in L, and η be a covector annihilating the common image in H. Write X=eφ and Y=wη. Both projections of the solution space to φ and to w are nonzero and the **sum of their dimensions is >N**. For each factor A_i, the last two equations of (1) then give

    (A_i)_LL e = μ_i e,   η (A_i)_HH = ν_i η,
    φ (A_i)_MM = μ_i φ,   (A_i)_MM w = ν_i w.

If μ_i != ν_i, every allowable φ would annihilate every allowable w, even when taken from different solutions; that contradicts the dimension sum. Thus μ_i=ν_i. In the C slot subtract μ_C I. The residual C_LL kills e and C_HH lands in ker η. Therefore f_L vanishes on the residual product because all F columns and the relevant C columns are supported on the same h-dimensional subspace of L*, while f_H vanishes because all F rows and the relevant C rows are supported in the same h-dimensional subspace of H. Their difference also kills the subtracted scalar part. Hence all terms below orbit size q^(kN) are killed, contradicting the nonzero value on T_k.

For k=3, this is already a four-coordinate witness: choose distinct low x,y and high a,z. The same scalar coordinate in the third slot cannot correct both the chart connecting a low-column swap to the oriented triangle and the chart connecting a high-row swap to its reverse.

Both lower proofs exhibit a **fixed linear functional** vanishing on every term whose orbit is too small, over every coefficient extension of F_q. The lower bound therefore also holds for the Zariski closure of tensors with such invariant supports (or for Laurent families with invariant reduced projective support and regular target limit). No assertion is made for nonsymmetric approximants. Since the upper bound is exact, the same sharp exponent holds in this equivariant border model.

## Upper bound: only pairs within k physical labels are needed

After separating row and column slots, T_k is a k-cycle permutation operator. Add the permutation operator T_(k-1)⊗I, with a (k-1)-cycle and a fixed final index. The two permutations have opposite signs in either exterior projection. Thus their sum lies in the product of the two kernels of the exterior maps. Moreover it has matching row/column coordinate **multisets** in every nonzero entry. In each multiset block its elements are therefore spanned by pure products with a row span P and a covector span W, each lying in the *same* coordinate subspace on at most k labels, and with each span of dimension at most k-1. Here is the local spanning argument. Repeated-label triples or k-tuples already lie in at most k-1 dimensions. On a distinct-label multiset, the adjacent-swap relations span the exterior kernel (subtract the signed sorted tuple). Each relation with two slot vectors u,v polarizes (u+v)⊗(u+v)-u⊗u-v⊗v, replacing the pair by a repeated vector. The unchanged slots plus that vector span at most k-1 dimensions. Taking the two kernels separately and then their tensor product proves the assertion. Enlarge both spans to dimension k-1 within a common k-coordinate space. For the base k=2 no exterior reduction is needed: use two-dimensional row and covector spans on each coordinate pair directly for Σ E_ij⊗E_ji.

For each selected pair of equal-dimensional subspaces P,W include its full B_n(q) orbit as a pair. The orbit has at most q^[kn+k²] elements. To see it, fix bases of P and W supported on a coordinate subset S of size k. For each external index j, the jth coordinates of the transformed P basis can depend on only the labels in S to the right of j (the corresponding row of g is upper triangular); the jth coordinates of the W basis can depend on only the labels to the left of j (use the corresponding column of g^-1). These two sets partition S, so jointly there are at most q^k possible transformed coordinates per external index. On S itself the two bases have at most 2k² entries in total. This upper bound does not require the two transformed bases to be independent of each other. The number of initial pairs is at most n^k q^(2k²).

Within each pair choose **all** local projective coefficient matrices of full rank in the first factor, and all nonzero local projective matrices in all the remaining factors. A local matrix lies in P⊗W, regardless of whether the restrictions of W to P are degenerate. The first full-rank factor identifies both P and W, so pair-support blocks are disjoint. They are permuted under conjugation. Each chosen block can represent an arbitrary local target (including zero) with every active weight nonzero, by the filler lemma below applied separately at each tuple of other factor lines. To subtract T_(k-1)⊗I, recursively apply the construction and append I. That support is disjoint from the main block family because n>k-1 and the appended scalar has rank n. Its asymptotic count is smaller. This proves the claimed upper bound including native-field nonzero weights.

### Nonzero weights on every local line, in every q>=3

In a b×b coefficient space (b>=2), partition invertible projective matrices into the left-shear orbits `(I+t E_12)A`, t in F_q. They have size q, span at most two dimensions, and their displayed representatives sum to zero. The invertible matrices span the full space (their span is an algebra containing every E_ij for i!=j and hence each E_ii). Express the desired matrix in an invertible basis and, within each orbit, add a constant nonzero coefficient to every displayed representative, avoiding cancellation of the basis corrections. When q>=4 at most two values must be avoided per orbit.

For q=3 take a basis with distinct shear orbits. In dimension two use I, diag(1,-1), E_12+E_21, E_12-E_21. In b>=3 use I, I+E_ij for i!=j and (i,j)!=(1,2), and I+E_ii for i>=2, adding `I+E_11+E_12+E_23`. All these matrices are invertible, and the final one fills the missing E_12 coordinate. Among the matrices with identity lower rows, their first rows differ by directions other than E_12. All other lower rows differ projectively, except that in b=3 the diagonal updates I+E_22 and I+E_33 may differ by a global scalar on their lower rows; scaling then changes the first-coordinate value in row one, which their shear does not change. The final matrix has the same lower rows as I+E_23 but a different first-coordinate value, and cannot be shear-equivalent to it. Hence there is at most one forbidden coefficient value in each orbit, and two nonzero choices.

### Native binary and nontrivial coefficient extensions

The four-coordinate order-four transvection from [transvections.md](transvections.md) belongs to this Borel group: realize it in the off-diagonal 2×2 block of an upper block matrix with identity diagonal. Its literal obstruction applies to every cycle by setting k-2 inputs to I and using the first and last evaluation matrices in that proof. Since a binary projective line has only one nonzero scalar, native support invariance is literal. In a finite coefficient extension F_Q with Q>=4 the same upper construction uses native F_2 row/covector spaces and group orbits, and the local filler uses all F_Q lines; Q is fixed independently of n. In an infinite extension use native binary invertible representative matrices as the full first-factor set. They span, and their sum is zero: every nonzero column vector occurs equally often, and each coordinate occurs as 1 in an even number of such vectors when b>=2. One constant nonzero coefficient on this set avoids finitely many cancellations. The native binary matrices also supply the other local projective lines. Thus the nontrivial extension incurs only local constants, while the shear lower is unchanged. For q>=3 but a literal term-permutation requirement the same transvection argument (or embedded F9 when q=3) also gives nonexistence.

## Replay

Run `python3 -B borel_cycle_test.py`. It checks paired exterior functionals and scalar cancellation over multiple characteristics and lengths, verifies shear-commutator equations and lower witnesses by exact linear elimination, and verifies the F3 basis used for all local full-support fillers in sample dimensions. These are checks on the proof ingredients; the (q^{kn}) bound follows from the proof rather than enumerating all large supports.
