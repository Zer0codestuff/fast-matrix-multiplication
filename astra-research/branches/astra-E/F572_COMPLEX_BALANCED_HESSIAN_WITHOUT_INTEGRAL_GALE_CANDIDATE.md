# Balanced Hessian decomposition over C, without an integral Gale lattice

Private candidate delta to the scalar rank prerequisite for F565/F568/F569 and F566. The other proofs remain in their stated rational scope pending review of this replacement. This is a geometric/analytic finite-dimensional argument, and would give the same *exact lower* for every characteristic-zero coefficient field by reduction to C. No positive-characteristic, border-rank, or priority claim.

## Lemma: scalar rank is the sum of ranks minus one of a balanced partition

Let nonzero, pairwise nonproportional covectors λ_i span A*, and let c_i∈C be nonzero with b_i=c_i λ_i and Σ_i b_i=0. On the complement of the λ_i-hyperplanes consider

    H(a)=Σ_i b_i⊗λ_i / λ_i(a) : A→A*.

Let r be its generic rank. At an a in a common generic open there exists a partition into balanced blocks B_j with Σ_{i∈B_j}b_i=0 and

    r=Σ_j(dim span{λ_i:i∈B_j}−1).

In particular r<dim A−1 implies there are at least two blocks, since a single block spans A*. Nonproportionality and nonzero coefficients imply every balanced block has side rank at least two.

### 1. Kernel directions are affine-flat gradient directions at any local constant-rank point

Choose local analytic branches and set G(a)=Σ b_i log λ_i(a). Its derivative is the symmetric matrix H(a). Near a generic point, holomorphic constant-rank theorem identifies the local image of G with a submanifold M whose tangent at G(a) is im H(a). On the local connected fibre of G at that point the tangent of M is fixed; hence by symmetry the tangent of the fibre is the fixed annihilator K=ker H(a) of that tangent. It follows that the local fibre is open in a+K: its projection to a complement of K has zero differential and is constant, and dimensions agree. This uses a local submanifold and no global single-valued logarithm. Also a lies in K by Σ b_i=0.

### 2. Residues identify balanced blocks

On K define α_i=λ_i|_K/λ_i(a), a nonzero functional since α_i(a)=1. Partition slots by equality of these functionals on K. Choose x∈K where their distinct scalar values are nonzero and pairwise distinct; finitely many proper hyperplanes can be avoided. The line a+t x lies in the local fibre for small t. Differentiating gives a rational identity in t,

    0=Σ_i b_i α_i(x)/(1+t α_i(x)).

Its residues at the distinct poles force Σ b_i=0 separately in each exact equality block. (The result also follows for a possible zero value by total balance, but the stated generic choice avoids this.)

### 3. Generic hyperplane truncation forces the exact rank count

Write U_j=span{λ_i:i∈B_j} in A*, and W_j=U_j∩ker(a) in A*. By definition x∈K annihilates each W_j. Conversely, if x annihilates all W_j then λ_i(x)/λ_i(a) is constant within each j, and balance makes H(a)x=0. Thus r=dim Σ W_j.

Before finding K, choose a generic enough for the generic-hyperplane dimension theorem for every family of U's arising from a partition of the finite slot set; this is a finite intersection of open conditions (and require constant rank and all denominators nonzero). Apply the [Lovász generic hyperplane / Dilworth truncation formula](https://arxiv.org/abs/2508.04798), Thm 2.10 in the primary modern exposition. It says

    dim Σ_j W_j = min_Π Σ_{C∈Π} (dim Σ_{j∈C} U_j − 1),

where Π partitions the set of blocks. For a minimizing partition Π let W^#_C=(Σ_{j∈C}U_j)∩ker(a). The inclusions give

    r = dim Σ_C Σ_{j∈C} W_j ≤ Σ_C dim Σ_{j∈C} W_j ≤ Σ_C dim W^#_C = r.

Consequently Σ_{j∈C}W_j=W^#_C for every C. Every x∈K annihilates this full hyperplane in the merged U-span, so all normalized functionals α_i agree on the merged block. The equality blocks were already maximal; every C is a singleton. Therefore r=Σ_j(dim U_j−1). This supplies the implication from rank deficiency to a low-rank balanced partition without an integrality or rational-realization premise. No assertion about rank at a special pivot.

## Application to the exact two-column rank lower

An exact decomposition over any characteristic-zero field uses finitely many coefficients. Embed their finitely generated field into C; it suffices to rule out the complex decomposition. Fix generic geometric inner t, right y and output covector η, represented by algebraically independent choices over the coefficient field embedded in C, and use the exact F377 residue construction. The finitely many active projective rays are pairwise distinct, with b_i=c_iλ_i, nonzero generic scalar c_i, and total balance by the exact linear cross identity. Apply the lemma on their span. Its proof chooses generic pivot a only after t,y,η, and all hyperplane conditions are finite over those data. Every scalar balanced-subset identity at the chosen t,y,η gives an identity of the complete partial-residue polynomial: evaluation at an algebraically independent tuple is injective, and all potential subsets come from a fixed finite set of original terms. Clearing the nonzero projective normalizations is unnecessary when writing each block as the sum of original W_r⊗λ_r(t)⊗β_r^⊥(t). Comparing coefficients produces balanced outputs I₂⊗S_j just as in F378.

At R=(n+2)m+n−2 with m≥n≥6, the elementary F402 lower excludes active span≤n−3, and Yang on n−2,n−1 excludes the two larger proper spans. If H rank≤n−2, the lemma gives g≥2, side support ranks u_j≥2 and total M=Σu_j=r+g≤n−2+g. The F568 direct restoration bound uses only Yang (including the Shitov 2-row bound) and yields ≥(n+2+g/2)m>R. Thus rank n−1 for the scalar Hessian over C. This same rank bound replaces the rational FI/Gale step for all considered n, including n6/m6,7; all other ingredients are geometric characteristic-zero or Yang arbitrary-field. The replacement extends the coefficient field whenever the corresponding n,m argument is otherwise covered. It does not repair any unrelated error in the broad transport. In particular keep the currently reviewed F565/F566 audience wording rational until this delta is independently checked.

Potential audit focus: holomorphic symmetric constant-rank fibres (only local, not global), generic hyperplane conditions for all finite partitions chosen before the resulting blocks, inference of complete balanced identities from algebraically independent t,y,η, and a check for other hidden rational-only steps in predecessor dossiers. The primary truncation source is Antolini–Dewar–Tanigawa, and the argument uses only its codimension-one case, not an arbitrary non-generic truncation.
