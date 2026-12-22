# C1144. Type-II octonion threshold: common square code, and every pair intersection must be radical

At P=2m and head rank one, the surviving C1135 Type-II residue must have an exact fully incident length-17 tape. In ANY such tape:
1. the coefficient images of N² are one common four-dimensional space D in all three modes;
2. every pair intersection of complete eight-dimensional row spaces is wholly radical, of dimension six. In particular NO pair can share a row with nonzero scalar quotient χ.

This is not yet a full exclusion of Type II; the all-three radical-intersection case remains. The proof uses the actual gate incidence from C1137 and ordinary exact arguments.

## 1. What any pair intersection implies

Use the C1137 normalization, weighted dot B, complete row spaces A,Bc,C and their radical images R,S,T. Every complete pair intersection has dimension at least six. Identify the physical preimages in two slots as in C1137: a shared row has the same χ in both. The triple-radical tensor is the volume γ on N/N², and evaluation at the unit in any slot gives the perfect skew middle pairing Ω (keep the radical arguments in their original order). The three planes of degree-two vectors, mod z, are perfectly paired with the respective three-dimensional N/N².

If a complete pair intersection contains a unit-like row, the proof of C1137 §2 applies at length 17 with one fewer dimension: on its shared radical preimages the relative map induces ±I mod N² after comparison with the unit-like row and a third input in N². Exchanging two shared radical rows then forces their image in N/N² to have dimension ≤1, since γ is a volume. The radical intersection has dimension ≥5 and N² has dimension four, hence it has dimension exactly five, contains the full N² in each mode, and the complete intersection has dimension exactly six. The coefficient images of N² therefore coincide for that pair.

If every shared row for the pair is radical, let L be the ≥6-dimensional intersection. Its two projections P,Q to the respective physical N/N² have ranks at least two (the kernel in each radical space has dimension four). Symmetry on the common rows tested against an arbitrary third radical gives

    P(x)∧Q(y) = P(y)∧Q(x)     for all x,y∈L.

Taking x in ker P forces Q(x)=0 by dim im P≥2, and conversely. If both have rank three, their common-kernel quotient makes Q=JP for invertible J on a three-space, impossible by the basis argument in C1137 §3 (u∧Jv=v∧Ju forces J=0). So both have rank two, giving dim L≤4+2=6, hence equality, and the common four-dimensional kernel is exactly the two images of N². This proves part 1 in every case and the stated intersection sizes whenever the unit-like case is absent.

## 2. A shared unit in one pair forces a four-block algebra

Assume a pair (say Bc,C after relabeling) shares a unit-like row u, normalized χ(u)=1. Their radical intersection has dimension five by §1, hence dim(S+T)=9. Put P=DR for the linear span of coordinatewise products of the common square code with the remaining radical code. Then P⊂(S+T)^⊥: in each case evaluate one N² input and two radical inputs in the suitable roles; the triple-radical volume gives zero. Since 1∈D, we have R⊂P. Equality P=R is impossible: u annihilates R by the cross pairing, yet (d,x)↦B(u,dx) on D×R has rank three by the perfect physical degree-two versus degree-one pairing with the unit-like third input. (Its radical component contributes zero because d is in N².) Thus dim P=8 and P=(S+T)^⊥. The row u is in P, since it is in both complete spaces and therefore annihilates both S,T. Also u annihilates R.

Let H=St(P) for the coordinatewise algebra. With 1∈P, H⊂P. Moreover H⊂P^⊥: 1∈P^⊥ and B(h,p)=B(1,hp)=0 for h∈H,p∈P. Both HD and HR are understood as linear products with H. Their product equals P (H is an algebra stabilizing P), so by [Mirandola–Zémor, Theorem 3.3](https://arxiv.org/abs/1501.06419),

    8 ≥ dim(HD)+dim(HR)−dim H.

There are only two possibilities R⊂HR⊂P.
- If HR=R, then dim HD≤dim H+1. As H,D⊂HD, this gives dim(H∩D)≥3. For each d∈H∩D and x∈R we have dx∈R, so B(u,dx)=0. The left kernel of the rank-three form on the four-dimensional D is only the constant line, contradiction.
- Thus HR=P. The inequality gives HD=H, so D⊂H. Every unital subalgebra of K^17 is the block-constant algebra for a partition: declare two coordinates equivalent if all its functions agree, choose a linear combination separating the finitely many distinct block evaluations (K infinite), and interpolate the block indicators. Write h=dim H for the number of blocks. P decomposes as an H-module and contains each block constant. The space (Du+H)/H has dimension at most the number of blocks where u has a nonconstant component, since d∈D⊂H is scalar on each block. The matrix of B(u,dx)=B(du,x) factors from (Du+H)/H to R*, since H⊂P^⊥; its rank is three. The nonzero class of u lies in the kernel (u annihilates R; if u∈H the whole form vanishes). Therefore at least four blocks have a nonconstant component of u. P must have at least one further dimension on each such block, so 8=dim P≥h+4. As h≥dim D=4, equality holds and D=H is the four-block algebra.

## 3. Four blocks contradict the radical determinant

D now has four block indicators e_L. Each projected physical radical row space on each block has dimension at least two. E.g. if the projection S_L were all constants, pairing the indicator e_L in the other radical slot with arbitrary S against the remaining unit would give zero: each S product with e_L is a scalar times e_L and that unit annihilates D. This is impossible as the radical-vs-D bracket has rank three and only the global constant vector is in its D kernel. Apply the same argument to R,T. The projected dimensions of R sum to eight by P=DR, hence R has exactly dimension two on each block. The projected dimensions of S and T are respectively dim DS and dim DT, at most nine: DS annihilates R+T, and DT annihilates R+S, both dimension at least eight because every radical pair intersects in dimension at most six by §1. So each of S,T has at most one exceptional block of projected dimension three; all other projected dimensions are two.

The radical trilinear form is the sum of its literal four block contributions. A block contribution kills constants in **any** of its three inputs: replace that block by its constant indicator in the corresponding whole radical space, then a triple with this D input is zero, and only that block contributes. Hence each block factors through the quotient of each projected local space by its constants. For R this quotient is one-dimensional on every block. If S,T have no common exceptional block, each block has at least two such one-dimensional quotients and gives one rank-one term, so the 3×3×3 determinant γ would have rank ≤4. If S,T have the same exceptional block, restrict the first (degree-one) space to the two-plane making its R local nonconstant coefficient zero at that block. That coefficient is a nonzero linear functional on R/D because R_L is two-dimensional. The remaining three blocks give at most three terms on this restricted determinant pencil.

Neither outcome is possible. Any two-plane restriction of one leg of the determinant volume is a pencil of skew 3×3 matrices, with each nonzero slice rank two and no common right or left kernel of two independent slices. A three-term decomposition of that pencil would make the three long left and right factors bases by conciseness, and a generic linear combination of the two short slices would then have full rank, contradiction. Thus every such pencil has rank at least four. The full determinant rank is at least five by killing one term along a short hyperplane (the pencil still has rank at least four), or by [Ilten–Teitler](https://arxiv.org/abs/1503.00822). These arguments concern exact ranks, not numerical limits.

This contradiction rules out the originally assumed unit-like row in any pair. Relabeling changes only skew pairing signs, not their ranks or zeros; the proof uses the role-independent volume and distinguished socle contraction.
