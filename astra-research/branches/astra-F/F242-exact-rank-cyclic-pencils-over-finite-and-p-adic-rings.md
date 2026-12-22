# F242 — Exact rank of every residue-cyclic regular matrix pencil

**Theorem.** Let (A,B) be an n×n×2 pencil over Z_p with A invertible and with the reduction of (M=A^{-1}B) cyclic. Let t be the number of **distinct** roots of its residue characteristic polynomial in Fp (regardless of multiplicity). Then its exact ordinary bilinear rank, over Fp, every Z/p^k, and Z_p, is the same:
    
    R = n + ceil((n−t)/p).

For rational p-integral input, if the excess is positive the construction even uses only rational p-integral factors. The rank-n case may require actual p-adic roots and need not be rational. This is an existence theorem: it does not assert that every residue factor list lifts. No claim concerns noncyclic residue, singular pencils, three or more independent slices, or ordinary square MM rank.

**Prior-art context.** The slice-rank counting bound below is elementary; for the classic large-field criterion and the failure of its hypothesis in small fields, see [Sumi–Miyazaki–Sakata, arXiv:0808.1167, Theorem 3.3 and Proposition 3.4](https://arxiv.org/abs/0808.1167). The construction here removes a cardinality restriction on the full cyclic locus, giving the explicit small-field rank formula and the same rank over the integral local lifts. No publication or priority claim.

## 1. Lower bound over the residue field

Normalize A to I. In a length n+s formula, each nonzero two-coordinate decoder vanishes at exactly one of the p+1 projective points. At a finite point corresponding to x, the evaluated pencil xI−M has rank n except at the t residue roots, and rank exactly n−1 at those (cyclic companion has kernel dimension one over any field extension at an eigenvalue). At infinity the slice I has rank n. Therefore the number of vanishing terms is at most s at each non-root point and at most s+1 at each root. Summing gives n+s≤(p+1)s+t. The identity slice also excludes length below n. This lower bound applies at every higher precision by reduction.

## 2. Interpolation layout for the exact upper bound

Set s=ceil((n−t)/p) and f(x)=det(xI−M). If s=0 then t=n, so every root is simple in the residue field. Hensel and unit-pivot eigenvectors diagonalize M over Z_p, proving rank n. Now assume s≥1. Cyclicity mod p gives integral similarity to the companion of f by a lift of a residue cyclic vector and its invertible Krylov basis.

**When n≤ps:** partition the companion coordinates into s contiguous blocks of sizes ≤p. Replace the last column of each block (including the overall last column) by the last column of a split companion of that block's size, supported only in its block, with distinct tags chosen from 0,…,p−1. Every untouched shift column already stays in its own block. The modified matrix is the direct sum of the split companions. Each is integrally diagonalizable because its root differences are units (use the Vandermonde eigenbasis), so the modification changed a diagonalizable matrix in at most s columns, costing at most s dyads. Conjugate back to M. This case does not require the interpolation below.

**When n>ps:** the first s−1 blocks have size p, and the last has (d_s=n-p(s-1)=p+u), where (u=n-ps>0) and (u≤t). For each first block choose tags (α) equal to the integers 0,…,p−1. Choose a set Λ of u residue roots of f, represented by integers 0,…,p−1, and give the last block the p ordinary tags plus (λ+p) for each (λ∈Λ). Put (d(x)=\prod_{λ∈Λ}(x-λ)). It is crucial that in each duplicate residue pair the first tag is exactly the corresponding root of the *auxiliary* d, not necessarily a root of f. Divide f=dQ+R. The polynomial R has coefficients divisible by p, since d mod p divides the residue f.

For each block a set (g_a(x)=prod_{j∈a}(x-alpha_j)). Build a polynomial s×s matrix H as follows. Its first s−1 columns are (x^p e_a-e_{a+1}) for a=1,…,s−1. Split Q into base-(x^p) chunks (Q=sum_{i=1}^s x^{p(i-1)}Q_i), where earlier chunks have degrees <p and the final one is monic of degree p=d_s−u. The last column entries are
    h_i = d Q_i + 1_(i=1) R.
Thus expanding along this column gives det H=f, including s=1. For every column a, the vector polynomial (H_{ullet a}-g_a e_a) has component degrees <deg g_a: the monic highest terms cancel on the diagonal, and the off-diagonal degrees are smaller. Thus it has the interpolation representation
    (H_{ullet a}=g_a e_a+sum_{j∈a} w_j g_a/(x-alpha_j)),
    (w_j=H_{ullet a}(alpha_j)/g_a'(alpha_j)).
For ordinary singleton residues the denominators are units. In a doubled last-block residue the denominator has valuation exactly 1 and every numerator component is divisible by p, so all w_j are p-integral.

Factor each vector w_j as a scalar k_j times a vector v_j of length s. Choose (k_j=1,v_j=w_j) except at the **unshifted** tag (lambda) of a doubled pair in the last block. There (H_{ullet s}(lambda)=R(lambda)e_1), so set (k_j=R(lambda)/g_s'(lambda)) and (v_j=e_1), allowing k_j=0. Thus the corresponding shifted member always has k=1, and the unshifted member always has v=e1, even if its weight happens to vanish.

## 3. A diagonal plus at most s rank-one matrices

Let D be diagonal with the n tags. Define U n×s by row (k_j e_a^T) if j belongs to block a, and define V s×n by columns v_j. Set (M_*=D-UV). Over the fraction field, the matrix determinant lemma gives
    det(xI−M_*) = det(xI−D) det(I_s+V(xI−D)^(-1)U) = det H = f
because each a-th column of the inner factor is (H_{ullet a}/g_a). The equality is polynomial and therefore valid integrally. The pencil ((I,M_*)) uses the n diagonal products plus at most s rank-one corrections.

It remains to show that (M_*) is cyclic modulo p. Work over an algebraic closure of the residue field. For a potential kernel vector z at x=β, put y=Vz. The equations
    ((βI-D)z=-U y)
show that the zero-tag rows of every block with a unit k at that tag force that block's y-coordinate to vanish. For a root β outside Fp all tags differ from β, and the kernel dimension is that of the s×s matrix (H(β)) after scaling columns by units. Its first s−1 columns are independent because of their subdiagonal −1s. Thus nullity is ≤1.

For β∈Fp with s−1 ordinary blocks (possibly none), each ordinary block has exactly one β tag and k=1 there, so (y_1=…=y_{s-1}=0). Its feedback columns v_j at those tags are unit scalar multiples of (β^p e_a-e_{a+1}), found by evaluating the corresponding column of H. They form an independent (s−1)-bank, whose span excludes e1: annihilated by ((1,β^p,β^{2p},…)).

In this interpolation case the last block uses all p residues:
* If the last block has one β tag, k=1 there. All y vanish, and z is supported on s tags. The s−1 independent ordinary feedback columns imply nullity≤1.
* If the last block has two β tags, the shifted tag has unit k. Again all y vanish and z is supported on s+1 tags. The unshifted tag has v=e1, adding an independent column to the ordinary bank, so nullity≤1.

Thus every residue eigenvalue has one Jordan block, which is exactly cyclicity. Both M and M_* are then integrally conjugate to the companion of the *same* f: take a lift of a residue cyclic vector; its Krylov basis determinant is a unit; Cayley–Hamilton gives the companion identity. Conjugation transforms the displayed length n+s formula to the original pencil. All scalar divisions above are by either known unit pivots or tag differences of known valuation; no implicit extraction of rational roots is used when s≥1. For rational p-integral M all factors in this construction, including both Krylov transforms, are rational p-integral.

For the bare finite field statement lift the residue companion polynomial to a monic integer polynomial, use the just-proved local formula, then reduce. The same proof extends from Z_p to a Henselian discrete valuation ring with F_q as residue field by replacing p in the capacity and block sizes by q, choosing one lift per residue and using a uniformizer in place of the tag shifts p. In characteristic equal to the residue, polynomial interpolation occurs in the field of fractions with distinct lifted tags. The finite-level hypotheses are existential, not prescribed-slot. Nothing published.


## Independent replay

`f242-replay/check_f242.py` tested every monic residue polynomial through degrees 8 over F2 (510), 6 over F3 (1,092), and 4 over F5 (780), each with an exact integer lift having extra higher digits. Among these 2,382 cases, 357 exercise the doubled-tag interpolation, including both vanishing and nonvanishing special weights. The replay computes the exact characteristic polynomial by trace recursion, checks cyclicity by independence of the first n matrix powers modulo p, and separately checks split companions and changed columns in the easy branch. It also explicitly conjugates five complete rational tapes to companion form, tests precisions 1,2,7,31, and includes a coefficient with 1,025 bits, testing that the construction is not a small-height artifact. Finite tests are not the generic proof.
