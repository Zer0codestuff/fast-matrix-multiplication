# C1145. The remaining Type-II head-one exact-double-pole octonion chart is impossible

Combine C1139 (Type I), C1144, and the argument below. **No 17-term real octonion Laurent arc at P=2m can have common reduced head rank one.** The higher head ranks 2 and 4 and higher-pole arcs are still open. In particular this is not a real border-rank 18 theorem. As a corollary by the C1141 coarsening argument, for every fixed η>0 there is a uniform (not numerically evaluated) δ(η)>0 such that s_A(2)≥ηm in even one mode implies P≥(2+δ(η))m. The earlier 1/3 and weight-sum restrictions are no longer needed for that separated-head pole gap.

## 1. Common six-dimensional radical intersection and a two-dimensional moment budget

Retain C1144's normalization: three complete row spaces A,B,C of dimension eight in k^17 with weighted nondegenerate Bform, radical spaces R,S,T of dimension seven, and one common square code D of dimension four. We distinguish the bilinear pairing by writing ⟨,⟩ for Bform. The three complete pair intersections are wholly radical of dimension six. Every radical space annihilates both other complete spaces. A row from N² in any slot kills the triple-radical moment. These hypotheses hold over the ordered residue field as well as over R.

Let I=R∩S∩T. Its dimension is at least five. If it were five, T=(R∩T)+(S∩T)⊂R+S from the intersection dimension count. The pairwise sums then all coincide with the same eight-space. Each complete space annihilates the other two radical spaces and would therefore lie in the same nine-dimensional annihilator, forcing its pair intersections to have dimension at least seven. This is impossible. Thus I has dimension six and is exactly each pair intersection, both for the radicals and the complete row spaces. D⊂I.

The same nine-dimensional-annihilator contradiction applies if dim(R+S+T)=8, since then their pair sums again all coincide. Since all three radicals contain the common six-space and add at most three dimensions, dim(R+S+T)=9. Let DI be the linear span of the coordinatewise products of D with I. It annihilates R+S+T: to evaluate against any remaining radical row, put d∈D and x∈I in the other two slots, then use zero volume with one N² input. Hence dim DI≤17−9=8, and I⊂DI because the all-ones vector belongs to D. The unit rows u_A,u_B,u_C annihilate I since I sits in all radical spaces. It follows that the three bilinear forms

    F_A(d,x)=⟨u_A,dx⟩, F_B(d,x)=⟨u_B,dx⟩, F_C(d,x)=⟨u_C,dx⟩

on D×I belong to a space of dimension at most dim(DI/I)≤2. This uses all three annihilator constraints; it is not dimension-counting the span of the physical unit variables alone.

## 2. Pairwise symmetry forces three independent unit-induced forms

On the physical residue identify X=N/N² and Y=N²/kz as dual three-spaces by its skew form Ω. Choose the sign Ω(x,y)=xᵀy when x∈X,y∈Y. For each slot j, D/k1 maps isomorphically to Y by Q_j; I/D maps injectively to X by P_j. Indeed C1144's no-unit intersection computation gives precisely rank two, kernel D, and furthermore **all three images P_j(I/D) are the same two-plane L in X**. For clarity that last implication follows by taking a basis v,w of the two-plane im P_i: the exterior identity P_i(x)∧P_j(y)=P_i(y)∧P_j(x), with preimages of v,w, forces the components of both P_j images outside span(v,w) to vanish. The third test slot in this identity ranges over its entire radical, not just I, so the volume test truly detects the two-vectors.

Choose the basis of D/k1 using Q_A=I and put M=Q_Bᵀ, N=Q_Cᵀ. Since the literal coefficient products dx and xd are the same, comparing T(d_A,x_B,e_C)=T(x_A,d_B,e_C) yields

    P_B = −M P_A.

The same exchange in A,C gives P_C=−N P_A; B,C gives Q_Bᵀ P_C=−Q_Cᵀ P_B. The chosen orientation sign is consistent because at a unit the two radical arguments retain their order. As a result (MN+NM)P_A=0. Both M and N preserve L, act invertibly there, and anticommute there. This uses membership of all P_j images in the *same* plane L; it does not assert global anticommutation on the full three-space.

Evaluate the three unit forms with d as the first of the two radical arguments. Up to their fixed signs the representing 3×2 matrices are MN P_A, N P_A, M P_A. Since P_A onto L is an isomorphism from I/D, these are independent: for a putative dependence α M+β N+γ MN=0 on L, the anticommutator with M isolates α M², invertible when α≠0; similarly β=0, and then γ=0. Thus the literal three forms are linearly independent, contradicting §1's two-dimensional budget.

## 3. Pole-gap scope

C1141 coarsens any sequence with P/m→2. If s_A(2)≥ηm with fixed η>0, the resulting common symmetric threshold spectrum has one exponent-zero coordinate, so this is a head-rank-one threshold over an ordered residue field. C1135's order/residue classification and the fully incident proofs C1137/C1139/C1144 and §§1–2 hold over that field: only characteristic-zero linear algebra, norm positivity for construction of the residue, and Schur Kneser for the respective coefficient field were used. Both residue types are now excluded. Hence the separated-head chart has a uniform positive relative pole gap, non-effective in this proof. A near-threshold sequence can still have s_A(2)/m→0 and promote head rank in the coarsened field; t=2 and t=4 are expressly not treated.
