# F658 · Explicit physical quotient lock over a fixed finite field

**Alternate explicit transfer lemma for F657; D682/C887 already give the fixed-field quotient hardness via different rank guards.** No generic Zariski avoidance over a fixed finite field is needed for the physical lock. With the constant slack s of the protected machine, add 2s+2 tracked null stencils of constant length. The resulting rational-style elementary flip paths over one sufficiently large fixed odd prime field lift to the prescribed literal target even in the standard physical quotient. Combined with F657, this would give fixed-odd-field PSPACE-completeness in the original orbit convention, optionally with F648 irreducible endpoints. Nothing here resolves F₂.

## 1. Embedding and explicit full-rank sentinel factors

In the F657 coordinate-anchor embedding choose N at least the largest (full augmented) leg dimension and embed each whole core leg linearly into a single physical matrix row, not the marker row ρ. Its atoms then have matrix factor rank ≤1. Each ordinary or compensating stencil factor is a coordinate matrix plus a single marker row, hence rank ≤2. Retain all the C890 independence features. The overhead in side length is polynomial; we do not need the additive recurrent setting of D729 for this lemma.

Use 1-based matrix indices. Fix cyclic S with S e_j=e_(j+1) modulo N. Let
```
EA=E12, EB=E34+E56, D=diag{7,9,11}, T=diag{1,3,5,7,9,11}.
A(x)=I+x EA, B(x)=I+x EB, C(x)=S+x D.
```
A,B are invertible nilpotent perturbations of I. C=S(I+xS⁻¹D) invertible because (S⁻¹D)²=0. In particular A(x)B(x)C(x)=S+xT (the product of the private small offdiagonal blocks vanishes and (EA+EB)S provides the other three selected diagonal cells). Set marker row ρ outside the first dozen indices, and choose J, its columns, outside the first dozen and outside ρ, ρ±1, with J−1 also avoiding the fixed small blocks and ρ. These choices cost only O_K(log r) positions by F657 and are easy for N sufficiently large. Define F(z) to be the single row with repeated base-field extension Vandermonde coefficients in J. For C use the matching row −2F(z)S in positions J−1. This is a fixed invertible scaling/permutation of the feature coordinates in C. The A/B/C offsets contribute zero at all their own marker sites (in row ρ the corresponding base factor row has its only nonzero at ρ,ρ,ρ−1). Ordinary anchor offsets spoil at most one feature site. Thus F657's K-wise quotient independence applies even with the new sentinel stencils: all labels remain distinct and every nonzero marker combination has K+1 identical occupied sites after base expansion. All other stencils can use the same fixed marker leg maps with standard coordinate offsets.

For a fresh tag g_i and chosen parameter x_i, take node factors
```
t [A(x_i)+F(g_i+t)], t [B(x_i)+F(g_i+t)], t [C(x_i)−2F(g_i+t)S],
```
with the alternating binomial weight w_t on the first. Each factor is degree≤K in the base-field node t, vanishing at zero; the tensor stencil of L=3K+1 nodes has null sum by finite difference. All sentinel node factors have full rank N. Indeed A(x)F=B(x)F=F, F B(x)=F, F²=0, and F C(x)=FS; the modified A,B are products of invertibles with I+F, and C−2FS=(I−2F)C is invertible. Multiplying the three modified matrices gives **exactly** S+xT (the two marker rows from the first product cancel the third), before scalar weights. Thus their atom trace fingerprint is w_t t³·6x_i over the base field.

## 2. Identify labelled sentinel nodes literally

Only the sentinel atoms have all three factors full rank, since all other target atoms have rank≤2 in each leg. These ranks up to permutation are physical invariants. Require only that the distinguished t=1 node in each sentinel has a fingerprint different from all other **sentinel** nodes, not from arbitrarily many nonsentinels. In the integers, w_1=L and w_t t³≠L for t>1: if t<L then |w_t|≥L and t³>1, and if t=L then |w_L|=1 and L³>L. Choose a fixed p exceeding all absolute weight products/these differences and 6; then their values are nonzero and the indicated distinctions survive. Choose the constant number 2s+2 of x_i∈F_p^× by avoiding finitely many constant scalar multiples of earlier choices. This ensures both directions of all required pairwise comparisons for distinguished nodes, and can be hardwired independently of N. A physical orbit lift to gH preserves ranks and μ=tr(ABC), so any distinguished node that is still literally present in gH must be fixed by g (apply g⁻¹, use the uniqueness among high-rank nodes of H). Exterior tracking retains at least two such nodes.

## 3. Two fixed nodes force the physical action to be trivial

For each retained pair of distinguished labels use the invariant
```
rho(X,Y) = min over λ∈F_p^× of rank(XY⁻¹ − λI).
```
For invertible X,Y it is preserved by simultaneous left/right multiplication on the two matrices, independent nonzero scalar multiples, and transposing both (the transposed ratio is similar to the transpose of the original ratio). Hence it is a projective left-right invariant on that labelled pair; it transfers between legs if a physical symmetry permutes them.

For the first leg, the difference between the two normalized t=1 factors is rank 2: rank 1 on the E12 block, plus their distinct marker row difference, with disjoint row and column supports. The latter is nonzero by distinct extension label features. In the second leg the corresponding rank is 3, and in the third it is 4 (rank 3 on D plus a shifted nonzero row, as p odd). Multiplying by Y⁻¹ shows rank(XY⁻¹−I) is respectively k=2,3,4. For λ≠1 this matrix differs from (1−λ)I by a rank-k update and has rank≥N−k>k if N>8. Thus the rho invariants on the three legs differ, ruling out *every* nontrivial interleg permutation, even with transpose. The common t=1 weight in a leg does not change this argument.

In the identity permutation sector the physical action is A→UAV⁻¹, B→VBW⁻¹, C→WCU⁻¹. Fixing an actual rank-one atom, not just its individual rays, imposes factor scalars with product 1, hence U must commute with its matrix product S+x_i T (ignore the common nonzero weight). For two different x_i, U commutes with S and T. S is cyclic, with e1 a cyclic vector, so its commutant consists of polynomials in S in every characteristic. If a nonzero coefficient at shift ℓ occurs in such a polynomial commuting with diagonal T, the support {1,3,5,7,9,11} must be invariant under that cyclic shift; entries at different shift offsets cannot cancel. For N≥24 there is no nonzero stabilizing shift (sending 1 into the support forces ℓ=2,4,6,8,10, which sends 11 to an element outside the support before wrapping). Thus U is scalar. Fixing one invertible A and one invertible B ray then makes V and W scalar. The induced action on all tensor atoms is trivial; equivalently their scalar factors multiply to 1. Thus the lifted endpoint is the literal H. The orbit lift preserves the underlying Def.4 edges as in F647. In the protected construction a no source therefore remains no modulo physical symmetry.

## 4. Replay and scope

`F658_fixed_field_explicit_lock_verify.py` exactly replays a base-label toy at p=10007, N=35, K=2, s=1. It checks full rank of all 84 sentinel factors, all six pairs' 2/3/4 invariants (with the stated rank inequality), four distinguished t=1 trace values, common product pencil, trivial circulant shift support, and every nonzero candidate entry in the four sparse null-stencil coefficient dictionaries. This does not claim the full hard reduction at p=10007; the actual one fixed prime must also satisfy the F657 packet/local-collision bounds, and extension Vandermonde labels cover unbounded explicit instance sizes. No publication.
