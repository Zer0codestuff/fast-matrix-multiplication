# A proposed metric dimension gap for the second Busemann conjecture

Research draft, 2 January 2027. This is a sufficient criterion. The unrestricted conjecture remains open in this argument. The constants below need not be effective. No theorem about automatic finite covering dimension is used.

## Statement

Let X be a classical Busemann G-space of finite covering dimension n ≥ 5. Use closed metric balls and write ρ(x) for the local extension radius. Call B(x,R) admissible if 100 R < ρ(x). Write P(B,t) for the largest cardinality of a subset of B in which d(x,y) ≥ t for every pair of distinct points of the subset.

**Claim.** For every n ≥ 5 there are δ(n) > 0 and c(n) > 0 with the following property. If X is not a topological manifold then, on every admissible ball and for every 0 < t < R,

    P(B(x,R),t) ≥ c(n) (R/t)^(n+δ(n)).

Every nonempty open subset of such an X has Hausdorff dimension at least n+δ(n). In particular one open subset of Hausdorff dimension n suffices for manifold recognition, even without local finiteness of n-dimensional Hausdorff measure. There is also a qualitative criterion using finite grids, independent of any dimension estimate.

**Known inputs.** By [Fujioka and Gu, §2 and Corollary 1.2](https://arxiv.org/abs/2609.21357), X is an ENR homology n-manifold, has the disjoint disks property and is a topological manifold if resolvable. We use [Quinn 1987, Theorem 1.1 and the corollary on p. 290](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/quinnres.pdf#page=6). The local index is locally constant and index one gives resolvability in our range. The corollary supplies an ε depending only on n for a proper degree-one map from an ENR homology n-manifold to Euclidean n-space that is an ε-homotopy equivalence over the unit disk, measured in the target. An open connected patch of index one suffices since X is connected. Normal neighborhoods have continuous geodesic interpolation, their closed balls are cones on their boundary spheres and their open balls are contractible. We use the local radius comparison ρ(y) ≥ ρ(x) - d(x,y) from [Berestovskii, Halverson and Repovš, Lemma 3.2](https://arxiv.org/abs/1105.1439).

## 1. One family of approximate Euclidean grids suffices

Suppose, to obtain a contradiction, there are nonmanifolds X_j as above of the same dimension, with distances rescaled by arbitrary positive factors. On the Euclidean closed unit ball D take triangulated grids of mesh tending to zero (transport subdivisions of a polyhedral ball by a fixed homeomorphism and measure mesh in D). Let b_j map the vertices to X_j. Suppose the center 0 is a vertex, ρ(b_j(0)) > 100 L in scaled units, L ≥ 1 is fixed, η_j → 0, and

    L^(-1)|v-w| - η_j ≤ d(b_j(v),b_j(w)) ≤ L|v-w| + η_j.

Extend b_j to g_j on D by coning in a fixed vertex order on each simplex. Each vertex set of a simplex has diameter at most L mesh + η_j. At each coning step, a geodesic starting at a vertex stays within the length of that geodesic from the vertex. For vertex-set diameter at most A, points of a k-simplex image lie within kA of its least vertex. Indeed the opposite face image lies within (k−1)A of its own least vertex, which is within A of the apex. All points are therefore within (k+1)A of every vertex. All required segments are short, and the prescribed order makes the maps agree on faces. Enlarging η_j by an amount tending to zero gives the same two coarse inequalities on all of D.

Write g=g_j, o=g(0). For each coordinate i define a continuous approximate inverse h on X_j by

    h_i(y) = inf over z in D of (z_i + L d(y,g(z))).

It is L-Lipschitz per coordinate and z_i - Lη_j ≤ h_i(g(z)) ≤ z_i. Thus ||hg-id|| ≤ e_j = √n Lη_j → 0. Put U = open B(o,a) with a=1/(4L), V = g^(-1)(U), K = g(D) ∩ U. For large j, g(∂D) avoids the closure of U and all zeros of hg lie in V. The restricted map V → K is proper. No control of zeros of h outside the image is presumed.

**The image covers U.** Write T⁺ for the one-point compactification of T (adjoin an isolated point if compact). Set b=a/(16L). For |hg(z)| ≤ b, we have |z| ≤ b+e_j, so d(o,g(z)) ≤ L(b+e_j)+η_j < a/2 for large j. Thus the inverse image of the closed b-ball by h restricted to K is compact in K. Collapse the complement of the open b-ball in Euclidean space to infinity, identifying the quotient with the oriented n-sphere. Composed with this collapse, h on K extends by infinity to K⁺. The composite

    D/∂D = (int D)⁺ → V⁺ → K⁺ → Sⁿ

collapses the complement of V, uses the extension of the proper restriction of g, and applies this last map. It equals hg followed by collapse. It has degree one by straight homotopy to the identity before collapse, since ∂D remains outside the b-ball. Thus reduced Čech cohomology in degree n factors a generator through H_c^n(K)=H̃^n(K⁺), which is therefore nonzero. But K is closed in U. If U minus K is nonempty, the open-closed exact sequence gives

    H_c^n(U minus K) → H_c^n(U) → H_c^n(K) → H_c^(n+1)(U minus K).

The first arrow is onto by Poincaré duality for oriented homology manifolds and naturality for open inclusions (the map on H_0 is onto). The last group vanishes. U is connected and orientable because it contracts to o. This contradicts nonvanishing. Consequently K=U. Moreover the pulled-back class on U generates H_c^n(U)=Z, since its image under the above composite is a generator. This gives local total degree ±1 and avoids an assumption that all fibers of h are small.

**Control.** For y=g(z) in U we have |h(y)-z| ≤ e_j. Where |h(y)| < 1 this gives d(gh(y),y) ≤ L e_j + η_j. On the band a/2 ≤ d(o,y) < a, the upper grid inequality implies |h(y)| ≥ (a/2-η_j)/L - e_j. Restrict h to W = U ∩ h^(-1)(open B(0,4b)). It is proper into that target by the band estimate and compactness of the closed central ball. Its degree at 0 is ±1 because the class just computed on U is obtained by extension by zero of the generator pulled back from the target of this proper restriction. The image under g of the closed 2b-ball is in W, and every preimage in W of the closed b-ball is in the same component as o by the short geodesic homotopy to gh followed by g along a radial segment. Thus we may take just this open and relatively closed component of W and choose its orientation to get degree one. The connected image of the closed 2b-ball is in this component.

Identify the open 4b-ball radially with R^n, agreeing with division by b on the closed 2b-ball. Over the disk of radius 3/2 a controlled inverse is z ↦ g(bz), which can be extended outside the disk of radius 2 by first clamping radially to that disk. The homotopies from hg to the identity use Euclidean segments. Those from gh to the identity use the short geodesics just described, staying in U since y is in the central half-ball and the lengths tend to zero. Their tracks in the target have diameters at most e_j/b and √n L(L e_j + η_j)/b respectively. Both go to zero and the tracks stay inside the target disk of radius 2 for large j. Quinn's corollary gives index one, a contradiction. This proves the grid criterion, including the case of grids in different spaces.

## 2. A scale-independent lower bound on ball content

Let w(Y) be the infimum of the mesh (maximum diameter) of finite open covers of multiplicity at most n. On any admissible ball B=B(x,R),

    w(B) ≥ R/(4n).

Indeed a cover of mesh m < R/(4n) gives a partition of unity map p to a finite nerve of dimension ≤ n-1. Send each vertex to a point of its cover set and cone simplices as above to obtain q. For each y the simplex spanned by sets containing y has vertices within m of y, and all its image is within (2n-1)m of y since the distance to the common point starts at m and increases by at most 2m at each coning. Thus qp is homotopic to inclusion with displacement < R/2. This gives the same nonzero map H_n(B,∂B) → H_n(X,X minus x) as inclusion, by the radial cone structure and excision. But qp factors as a map of pairs through the nerve relative to the subcomplex spanned by simplices whose constituent sets have common intersection on ∂B, including all their faces. The image of this subcomplex misses x by the same estimate, and its relative n-homology vanishes by dimension. Contradiction.

The cover width agrees with the small-fiber polyhedral width: partitions of unity give one direction. For the other, small fibers of a map on a compact domain have open neighborhoods in its image with preimages of arbitrarily slightly larger diameter, by compactness. Refine in the polyhedral image to multiplicity ≤ n and pull back. By [Liokumovich, Lishak, Nabutovsky and Rotman, Theorem 1.5](https://arxiv.org/abs/1905.06522) we obtain

    H^n_infty(B) ≥ c_n R^n,

where changes from radii to diameters in Hausdorff content are absorbed into c_n > 0. The width argument also works for balls satisfying just 10R < ρ(x).

## 3. A sparse scale forces a manifold

Suppose there is a sequence of nonmanifolds as in §1, each rescaled so an admissible ball has radius one, and for some t_j → 0 and fixed C,

    P(B(x_j,1),t_j) ≤ C t_j^(-n).

Take Y_j=B(x_j,1/2). For each fixed 0<s<1/2 and sufficiently large j, a maximal t_j-separated set in the unit ball covers it by t_j-balls. Each s-separated point of Y_j requires at least c'_n (s/t_j)^n such centers within s/3, by applying the content bound to its s/5-ball and taking t_j < s/10. When computing content intrinsically, recenter each intersecting covering ball on the smaller ball and double its radius. The sets of centers are disjoint. Thus P(Y_j,s) ≤ C' s^(-n) for all sufficiently large j at each fixed s. Gromov compactness gives a subsequential compact limit Y. By transferring finite separated sets at scale s to sets separated by s/2, Y has finite n-dimensional Hausdorff measure.

For every y in Y and 0<s<1/4 its closed s-ball has width at least s/(32n). To see this, realize the convergence inside one compact metric space and choose y_j→y. Moving y_j toward x_j by at most s/4 (stopping at x_j if necessary) gives a center whose closed s/8-ball lies in Y_j and within 3s/8 of y_j. A subsequential limit of these smaller balls is a compact subset of the s-ball about y. Width cannot decrease at the limit: a finite open cover of the limit of mesh below a given bound and multiplicity ≤ n can be shrunk to a closed cover, then thickened slightly in the ambient space preserving both bounds by compactness, and restricted to nearby spaces. Width is monotone under restriction. The claim now follows from §2.

Thus Y has topological dimension ≥ n by positive width and ≤ n by finite Hausdorff measure. The same content-width estimate on its balls gives positive lower n-density everywhere, including at the boundary. [David and Le Donne, Theorem 1.1 and the discussion of Kirchheim's Lemma 4](https://arxiv.org/abs/1807.02664) provide a bi-Lipschitz map from a positive Lebesgue measure subset E of R^n into Y. This uses the positive-density version of their theorem.

At a density point z in E, rescaled sets (E-z)/s become uniformly dense in D as s decreases to zero. An omitted ball of fixed relative radius would contradict density in B(z,2s). For a sequence s→0 choose ever finer finite grids in D and approximate the vertices by points of these rescaled sets with errors tending uniformly to zero. Transfer their images to Y_j, choosing j diagonally so the ambient Hausdorff error is o(s). Divide distances in X_j by s. We have precisely the §1 inequalities with one fixed L and vanishing additive error. The centers' extension radii in these units tend to infinity. This contradicts §1.

## 4. Quantitative gap

Consequently for any fixed C there exists a number t_0(n,C)>0 such that every admissible ball of every nonmanifold in question satisfies P(B(x,R),tR)>C t^(-n) whenever 0<t<t_0. Choose C=2·8^n and fix such a τ<1/4. Put λ=τ/8. In the half-radius ball choose M=2 λ^(-n) rounded up to an integer many centers separated by τR/2=4λR. The closed λR-balls about them are contained in the original ball, pairwise separated by ≥2λR and admissible by the radius comparison. Iterate with this same M. The level-k balls have radius λ^k R and separation at least twice that radius. Put p=n+δ, δ=log(2)/log(1/λ)>0. If λ^(k+1) R < t ≤ λ^k R, then P(B(x,R),t) ≥ M^k ≥ λ^p (R/t)^p. Giving each child equal mass gives the same Hausdorff dimension lower bound by the mass distribution principle, since any ball with radius strictly below λ^k R meets at most one level-k ball. Every nonempty open set contains an admissible ball.

## 5. A radial regularity consequence

Let J(v,y,t) be the point at fraction t on the short segment from v to y. Suppose there is one admissible open ball and a dense set of apexes v therein such that for each such v, and for each t in [0,1], the map y ↦ J(v,y,t) on that ball is α-Hölder, 0 < α ≤ 1. The constant may depend on both v and t. Assume

    1 + α^(-1) + ... + α^(-(n-1)) < n + δ(n).

Then X is a manifold. In fact if A is any subset of the ball, the union of segments from a fixed such v to A has Hausdorff dimension at most 1 + dim_H(A)/α. Partition times into countably many sets with a common bound for the Hölder constant. On each, a cover of A by sets of diameters r_i < 1 lifts to a cover by O(r_i^(-α)) sets of diameter O(r_i^α) per input set, subdividing the time parameter and using bounded speed in time. This gives the bound by the definition of Hausdorff dimension, using positive radii and letting the mesh tend to zero. Take the countable union.

Cover a smaller concentric closed normal ball of radius R by relatively open sets of arbitrarily small mesh m and multiplicity ≤ n+1. As in §2 choose the nerve map p and cone back with q, moving the vertex images by less than m to the dense set. For m sufficiently small all simplices stay inside the original ball, and qp is within R/4 of inclusion. Its image contains the open ball of radius R/2: for every point there the map on local n-homology from the ball relative to its boundary agrees with inclusion and has nonzero degree. Each k-simplex image is an iterated cone over a vertex and has dimension at most the sum of the first k terms above by induction. The finite union therefore contradicts §4 in a nonmanifold. This argument needs no continuity bound at the apex in barycentric coordinates.

## Remaining issue

Nothing above supplies an upper bound on the packing numbers of an arbitrary G-space. Finite covering dimension alone supplies no such metric estimate. The still-needed argument could produce just one sequence of sparse scales, just the Euclidean grids of §1, or a different recognition criterion. No claim of priority or complete solution is made.
