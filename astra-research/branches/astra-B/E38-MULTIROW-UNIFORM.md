# E38: k(d−1) additional exact deletions and compatibility with cubic pair identities

For d≥5 and 1≤k≤d−4, use the E35 two-cut explicit column fills with fresh gamma (2,3). Let K be k lower-row logical labels, 3∈K⊂{3,…,d−2}; the simplest K is {3,…,k+2}. The ordinary E38 direct shear copies adapted A row d into all removed rows d+h, h∈K, and sets all complementary C columns to zero. This argument derives a uniform fill of these unobservable A rows, not a further rank-one-pair search. It preserves all the E38 baseline zero cohorts.

## Protected matrix of increments

For each h∈K introduce a row increment u^(h) supported on the upper d adapted columns. The E35 prior X fill only sees lower-row increments on their lower diagonal, so none of these increments affects the X fill. Write P_hj=u^(h)_j+u^(h)_L for j<L, P_hL=u^(h)_L, P_hD=0, where L=d−1, D=d. Rows h∉K of P are zero. With this choice the derivation of `E37-A-ROW-UNIFORM.md` extends by linearity:

```
G = 3 δgamma = P_33 − P_32,
δY_c(i,j) = s_c · (G/3 + P_ij − P_jj),     s=(1,−1,−1,1).
```

All outgoing protected edge, boundary, vertex and column recipes use a pair of opposite signs on the same arc, or the unchanged `ell_h = Y₂(h,h)+gamma`. Their increments vanish identically. The barred triangle `(0,2,3)` requires P_30=P_32. Each additional protected barred triangle `(h,2,3)` for h∈K\{3} requires

```
P_3h = P_hh − P_h2 + P_32.
```

This follows from its three signed arc entries: its increment is P_32−P_3h+P_hh−P_h2. These k distinct constraints leave k(d−1) degrees of freedom in the k×d table. Every C zero is automatically retained. The E38 baseline zero cohorts are in `../astra-E/E38-odd-multi-shear-uniform-zero-certificate.json`; there are k(3d+1) A-only, k(2d+3)+4 C(k,2) zeros in C (including the shared ones), with the ``edge(0,h),slot1`` exclusions already counted in E35. Thus total baseline deletions are k(5d+4)+4 C(k,2).

## Explicit triangular pivot family

Use raw unweighted A trace factors and put the synthetic factor weight on C. For a cube use the orientation written as a directed cycle; cyclically rotate to the increasing or decreasing stored representative. All cubes below have colour 0.

1. `cube(0,1,2)` gives G. Its base value q_* sets G=−q_*.
2. For each h∈K, `cube(0,h,D)` has increment G−P_hh. Let its base value q_hD set P_hh=G+q_hD.
3. For each h∈K and uncut real j, use `cube(0,h,j)`, with `cube(1,h,0)` when j=0. Omit (h,j)=(3,0),(3,2). These increments are G+P_hj−P_hh, and give P_hj=q_hD−q_hj. For h=3, take P_30=P_32=q_3D using the protection constraint and G definition.
4. For h∈K\{3} and j∈K\{h}, use `cube(0,h,j)`. Its increment is G+P_hj+P_j0−P_hh−P_jj, so set P_hj=G+q_hD+q_j0−q_hj for j≠3 and P_h3=G+q_hD−q_h3. For row 3 in these selected columns, the protection constraint sets P_3j=G+q_j2+q_3D.
5. Recover u^(h)_j=P_hj−P_hL for j<L, u^(h)_L=P_hL, and zero lower entries. The fill has O(kd+k²) scalar additions, with no nonunit factors. It can reuse the already-present pivot signals. No parameter solve is needed.

This is exactly k(d−1) different cube pivots; every one contains the unselected anchor 0. None belongs to the already-deleted cohorts. The formula uses only identities with ordinary row/column coordinates and the single synthetic vertex D, so the number of unselected labels need not be large.

## Combine with the E38 cubic pair identities

Each exact E38 pair identity on a triple of selected labels uses only tags supported on that triple and pivots on one of two barred triangle orientations. Our pivots all contain vertex 0, which is not selected. Our physical fill changes A only, so the two-factor tapes in the cubic identities are unchanged. The cubic pivots of different triples are distinct, and the supports do not contain the opposite orientation pivot. Thus the rank reductions add. For n21,33,47 and several cut counts the compiler independently expands these pair relations in exact Q and rechecks every output of random dense products. See `E38-ODD-ROW-COMPLETION-n*-uniform-cubic.json`; the general exact cubic relations are in E's `E38-odd-multishear-cubic-pair-identity.json`.

```
shape = (2d−k,2d,2d+1)
rank ≤ R_odd(2d+1) − [4d(d+1)+6d+2] − k(6d+3) − 4 C(k,2) − 2 C(k,3).
```

This is a constructive Q upper bound with a local proof, not an optimality or world-record assertion. Comparisons against particular project/public closures must specify the seed and composition scope. The use of a physical A row fill plus separate E pair-kernel elimination is exact even though a naive arithmetic implementation can add some linear gates.

## Exact limitation of this physical-row topology

Before requiring the protected zeros, the k deleted rows contain 2kd free adapted coefficients. For a general increment u^(h), write a_h=u^(h)_(d+h), p_hj=(Qu^(h))_upper_j, q_hj=(Qu^(h))_lower_j. The first E35 fill changes raw A through `−a_h` in the new X column of row h and `−sum_h a_h` in row L. Thus normalized raw blocks at logical row h change by `(p_hj−a_h, −q_hj+a_h, −p_hj, q_hj)`, and no other selected row contributes to these four entries. Their diagonal difference δ(X₃−X₀) vanishes because q_hh=p_hh−a_h. Hence all δ(a_j+b_j)=0, including D by closure. Outgoing protected edge (h,j),slot0 now forces p_hj=q_hj for j≠h. For ordinary j<L this kills every lower increment except a_h; at j=L it equates the last lower coordinate with a_h. Slot3 adds ell_h, with δell_h=δ(X₂+X₀)(h,h)=−a_h, so a_h also vanishes. These independent rows force all kd lower coordinates to zero. The k protected triangle equations force exactly the k further independent upper constraints described above. Thus the protected rank is k(d+1) and the residual dimension is exactly k(d−1), realized by our selected cube pivots.

Even if a variant reactivates s of these previously zero A-only products while keeping the same deleted axes and C map, dropping those s protection equations can release at most s new directions. Thus the *net* extra products that can be removed by solving additional **independent linear pivot equations in the same row space** cannot exceed k(d−1). This does not bound merges, dependent groups of additional zeros, other row maps on the C side, or arbitrary two-factor kernels. The cubic identities are outside exactly this physical-row topology.

## Exact single-leg saturation at d=16, k=3

At shape 29×32×33, all 32 rational relations from the independently computed H3 marked A-kernel lie in the sum of the 45 physical relations and 2 cubic relations. `E38-PAIR-UNION-n33-k3.json` records exact transfer of 692,080 normalized factor coefficients and zero new bases after clearing those 47 pivot columns. This is not a basis-size guess from a modular nullity.

It also proves that the **unmarked full A pair kernel** has dimension 47, with the following quotient argument. The 9 ordinary labels (remove 0,1,2,L and the three selected labels from the 16 real names) act by permutations of raw term tags; in raw gauge the three factor maps are equivariant. Both the physical kernel family and the cubic family are invariant under this permutation action. Fix any three ordinary names, so H3 permutes the other six. Each of the 3 physical rows loses 5 independent coordinate directions by setting the unmarked coordinates equal; the constraints on the fixed labels are unchanged. Thus the fixed physical subspace has dimension 45−3·5=30. The two cubic relations only use selected labels, so are fixed. The independent marked modular pair map has 5,330 columns and rank at least 5,298 (integer/rational gauge, 65,521 does not divide group-orbit denominators). A modular rank lower bound from any row compression is valid, because a compression cannot increase rank. Therefore the exact rational H3 invariant kernel has dimension at most 32, and these known fixed subspaces achieve 32.

Now take the orthogonal complement of the physical+cubic span inside the full kernel, using the standard rational scalar product on the raw tag space. It is stable under every ordinary-label permutation. Any nonzero vector in that complement has a nonzero coordinate on a tag naming at most three ordinary labels. Fix those names and, if needed, add more to obtain three markers. Averaging over that H3 preserves the nonzero coordinate and stays in the complement. This contradicts the marked dimension result (all choices of the three marked names are conjugate). So there is no further elimination of A factors by a pair relation on the B⊗C map after the 47 chosen pivots, at this concrete d and k. This makes no claim about the other two maps, other d/k, or arbitrary modifications of the tensor decomposition.

## Dependent edge zeros and better off-anchor gamma

For each selected h≠3, the physical pivot fill kills every colour-0 cube along (0,h,j) for j≠0,h, including D. Their weighted sum has zero coefficient on Y₀(0,h), because the weights of these other vertices sum to zero. Consequently R₀(h)+C₀(0)=2Y₀(h,0)+Y₀(h,h)+Y₀(0,0)=2Y₀(h,0)+2gamma. This proves an additional k−1 dependent A zeros at `edge(0,h),slot7`. They are disjoint from all earlier cut/pivot families and from the cubic relations on labels in K. The proof does not claim that they consumed independent row directions.

A further one-product improvement is uniform and uses a different, permitted gamma choice **only on A**. Choose its anchor pair (1,2), keeping B,C on (2,3) as before. The two A gamma-zero π slots 4 and 11 move from edge (2,3) to edge (1,2), disjoint from the previous defect/cut zeros; B and C keep their four source zeros. All E35 oblique star and structural zeros persist, since they depend on Y₂+Y₃, ell, or the unchanged C/B maps. In the E38 baseline only the k special A-only barred triangular zeros depend on the gamma choice (conservatively drop these k). The remaining A zero cohorts are opposite-colour sums or ell as above; C is unchanged. For upper-only row increments, the new gamma on rows/columns 1,2 has zero derivative, since neither anchor is selected. There are no protected triangle restrictions, so exactly kd physical directions are available (the outgoing edge constraints still force the lower halves to zero).

The same triangular solve applies with G=0: omit the gamma pivot and include the previous missing ordinary cubes for h=3, j=0,2, as well as each selected arc 3→j, j≠3. This adds exactly k **independent** cube pivots, offsetting the k lost triangular zeros. Every selected h now has the full weighted cube family, so the dependent t0 argument gives k (not k−1) zeros. The cubic dependencies are unchanged because they use only B and C and every chosen physical pivot still contains 0. Final upper bound:

```
(2d−k,2d,2d+1), 1≤k≤d−4,
rank ≤ R_odd(2d+1) − [4d(d+1)+6d+2] − k(6d+4) − 4 C(k,2) − 2 C(k,3).
```

This supersedes the earlier bound by k for the off-anchor version and by k−1 for the standard version. The latter is the one for which this note proves exact A-kernel saturation at d=16,k=3; the newer gamma variant is a different decomposition.

## Compiling the cubic parts without a new cubic edge charge

For a sorted triple a<b<c the eliminated A pivot in its increasing cycle is `Y₁(a,b)+Y₂(b,c)−Y₃(c,a)`; in its reverse cycle exchange b,c. The remaining seven triangle-side A signals per orientation are their old forms plus or minus this pivot. Group by directed arc before adding. The two cube forms require 2,1 adds beyond cached one-arc values, and the five triangles require 1,2,1,2,2, totaling **11** rather than the previous 15 (or 15+7 for a literal graft). Every one-arc signed combination is shared on its indexed directed arc, at O(k²) cost. The other two modes retain the previous 15-add budget per orientation (output pruning can only help).

At each directed edge x→y, slots 2 and 7 both subtract the sum of pivots over third vertices z. For z<min(x,y) the pivot is `Y₂(x,y)+Y₁(z,x)−Y₃(y,z)`. For z>min(x,y), excluding max(x,y), it is `Y₁(x,y)+Y₂(y,z)−Y₃(z,x)` if x<y, and `−Y₃(x,y)+Y₁(y,z)+Y₂(z,x)` if x>y. Prefix sums along incoming/outgoing arcs realize all these corrections with O(k²) affine gates. The implementation `--fast-cubic` tests every replaced factor against the literal substitution using exact sparse rational coefficient vectors. At d=16,k=12 the 440 pivot occurrences cost 4,840 internal A triangle adds, 3,344 affected complete factor forms replay exactly, and the resulting rank-12,849 rectangular circuit costs 105,324 linears (no runtime assertion). In the uniform scalar count the leading upper bound becomes `r+90 C(d,3)−8 C(k,3)+O(d²)` for k≤d−4; the physical fill and these prefix tables remain quadratic.
