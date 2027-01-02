# A controlled grid criterion for the second Busemann conjecture

This is a sufficient condition. The unrestricted existence of the grids is open in this argument. No appeal to the dimension manuscript is needed.

## Statement

Let X be a classical Busemann G-space of covering dimension n at least five. Put Q = [-1,1]^n with the Euclidean metric. Write D for its closed Euclidean unit ball. Fix L >= 1. Suppose that for a sequence of positive numbers t tending to zero there are finite t-nets A in Q, scales s > 0 and maps a : A -> X with

    L^(-1)|v-w| - t <= d(a(v),a(w))/s <= L|v-w| + t.            (1)

Suppose also that a vertex v0 with |v0| <= t has 100(L+1)s < rho(a(v0)), with rho the local extension radius. Then I(X) = 1 and X is a topological n-manifold. In fact one such grid suffices for t smaller than a positive constant depending only on n,L. Neither the location nor the scale needs to be fixed.

We use [Fujioka and Gu, arXiv:2609.21357v1](https://arxiv.org/html/2609.21357v1), §2, equation (2.2), Lemma 2.1, Theorem 1.1 and Corollary 1.2. In particular X is a connected, locally compact, finite-dimensional metric ANR and integral homology n-manifold, hence an ENR. Sufficiently small balls are cones on compact ANR homology spheres. We use [Quinn, *An obstruction to the resolution of homology manifolds*, Michigan Math. J. 34 (1987), 285-291](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/quinnres.pdf), Theorem 1.1 on p. 286 and the unnumbered corollary of §4 on p. 290. The latter supplies a constant epsilon(n)>0 for a proper degree-one map from an ENR homology n-manifold to R^n that is an epsilon(n) homotopy equivalence over D. The control is measured in the target. We construct the inverse and both controlled homotopies over a larger disk. All homology groups below have integer coefficients.

## 1. Interpolation

Use the rescaled metric d/s, denoted again by d. All little-o errors below are uniform in the grid, with n,L fixed. Triangulate Q with mesh at most t and with 0 a vertex, using a fine regular cubical subdivision cut into ordered simplices. Assign each vertex u an image a(v) with |u-v| <= t, taking v=v0 at 0. Extend on each simplex by geodesically coning its face opposite the least vertex to that vertex, using a single ordering. The restrictions on common faces agree. For this construction we need only simplices meeting D and their faces. Their vertex images lie within L(1+3t)+t of x0 = a(v0), and each has diameter at most (3L+1)t. On a k-simplex the image stays within k(3L+1)t of the least vertex image and (k+1)(3L+1)t of any vertex image for k >= 1, by induction using distance to the cone vertex and the triangle inequality. These bounds ensure existence and joint continuity of the unique geodesics for small t. The resulting continuous g : D -> X satisfies g(0)=x0 and

    L^(-1)|u-v| - e <= d(g(u),g(v)) <= L|u-v| + e,             (2)

where e = O_{n,L}(t), by comparing to vertices. Its image lies in the interior of the compact normal ball K of radius 3(L+1) about x0.

## 2. An approximate inverse and isolation of its relevant zeros

For i=1,...,n put h0_i(y) = min over u in D of (u_i + L d(y,g(u))). Each coordinate is L-Lipschitz on K. Equation (2) gives u_i-Le <= h0_i(g(u)) <= u_i. Write M = sqrt(n)L. Thus h0 is M-Lipschitz and |h0 g - id| <= M e.

There is a subtlety here. A zero of h0 on g(D) is close to x0, but additional zeros off g(D) could meet every boundary of a slightly larger ball. Following the separation idea in Neon's notes, we use only a one-scale perturbation, proved directly as follows.

Choose a finite open cover of K of mesh < t, oscillation of h0 < t per set and order at most n+1, by covering dimension. Use a subordinate partition of unity to map K into its finite nerve. Assign to each vertex an element of R^n within t of the value of h0 at a point in the corresponding open set, and extend affinely on the simplices. The choices can be made so that every set of at most n assigned vectors is linearly independent and every set of n+1 is affinely independent. These are finitely many open dense conditions. The affine map has finitely many zeros, all interior to n-simplices. Its composite h on K satisfies

    |h-h0| <= 2t,     |hg(u)-u| <= b := M e + 2t,
    |h(y)-h(z)| <= M d(y,z) + 4t.                             (3)

The zero set of h is a finite disjoint union of compact pieces of diameter < t, one per nonempty preimage of a zero in the nerve. Indeed, a positive barycentric coordinate confines the entire preimage to the corresponding open set.

Let C be the union of the pieces meeting g(D). Then C is compact and disjoint from the other compact zero pieces. For y = g(u) with h(y)=0 one has |u| <= b, so C lies in the closed ball of radius Lb+e+t about x0. Fix r = 1/(4L), and write B for the open radius-r ball about x0. For sufficiently small t, C lies in B, and g(boundary D) misses the closure of B by (2).

## 3. Excision and local degree

Let A = K minus the union of all zero pieces outside C. The image of g is contained in A. The maps of pairs

    (D,boundary D) -> (A,A minus C) -> (R^n,R^n minus {0})

are g and h restricted to A. Their composite has degree one by the straight-line homotopy in (3). The inclusion (A,A minus C) -> (K,K minus C) induces an isomorphism by excision, since the removed compact set is disjoint from C. The image of the fundamental class under g in H_n(K,K minus C) factors through

    H_n(K,K minus B) = Z,

because g(boundary D) misses B. This last group is Z by the radial cone and annulus description. Consequently the image of the fundamental class in H_n(K,K minus B) is a generator: its multiple under an integral homomorphism to Z is 1.

For every y in B this generator maps to a generator of H_n(K,K minus {y}). Indeed B is connected and orientable, and the restrictions of a relative class supported on the closed ball to local homology in its interior form a locally constant orientation section. At x0 the map is an isomorphism by radial retraction of K minus {x0} onto K minus B. Equivalently this is the usual local degree theorem on the oriented ENR homology manifold int K. If y were outside g(D), the image would vanish there. We have proved

    B is contained in g(D).                                    (4)

In particular, there are no uncontrolled zero pieces inside B. There was no assumption that the original extension h0 had isolated fibers.

## 4. Proper restriction and controlled homotopies

For y in B choose u with y=g(u). Equations (2) and (3) give

    d(y,x0) <= L(|h(y)|+b)+e,
    d(g(h(y)),y) <= Lb+e   whenever |h(y)| <= 1.               (5)

Fix R = r/(10L). Set W = B intersect h^(-1)(open ball of radius R about 0). Its closure is contained in the closed ball of radius r/3 about x0 by (5), for small t. Thus h on W is proper to the open radius-R target ball. Let W0 be the connected component containing x0. It is open by local path connectivity and closed relative to W, so properness persists. The image g(D_{R/2}) lies in W0 by (2), (3) and connectedness, where D_a denotes the closed radius-a target disk. All of C lies in g(D_b), since (4) holds and h vanishes on C. Thus W0 contains all of C and its only zeros are C.

By excision (W0,W0 minus C) maps isomorphically on homology to (A,A minus C). The oriented class on C induced by the generator in §3 is, up to sign, the restriction of the fundamental class of W0. To see the normalization, the class over B restricts to the same local orientation at each point, as just shown, and restriction to C agrees by the orientation theorem for compact supports in a homology manifold. Hence the proper degree of h on W0 is ±1, since its image at zero was computed in §3. Choose the domain orientation to make this degree +1.

Choose a radial homeomorphism P from the open radius-R target ball to R^n which is multiplication by 8/R on D_{R/2}. Then f=P h on W0 is proper of degree one. On D_2 take j(v)=g((R/8)v). The straight segments from f j(v) to v have lengths at most 8b/R. For y in f^(-1)(D_2), join y to j f(y)=g(h(y)) by its unique short geodesic. Its length is at most Lb+e by (5). This homotopy stays inside B by the radius bound, and the entire h-track stays within M(Lb+e)+4t of h(y) by (3). In particular it stays over D_{R/2} in the original coordinates and inside W0. The f-track has diameter at most 16(M(Lb+e)+4t)/R. All homotopies depend continuously on their parameters. These are controlled inverse data over a neighborhood of D, with errors tending to zero. If a global inverse map is desired for the local data, extend j by radial clamping to D_2 outside that disk. Only the data over D and its buffer enter the corollary.

Quinn's §4 corollary gives I(W0)=1, and Theorem 1.1(a) gives I(X)=1. This finishes the grid argument. The conclusion about manifolds follows using the resolution criterion and the disjoint disks theorem, subject to the dimension discussion below.

## 5. Immediate geometric consequences

A bi-Lipschitz image of a positive Lebesgue measure subset of R^n suffices. At a density point of the subset lying in the subset, rescale shrinking cubes centered there to Q. The rescaled subsets become arbitrarily fine nets: any hole of fixed relative radius would remove a fixed fraction of the cube. Choose finite nets and take s equal to the original half side length. The radius requirement follows from the positive extension radius at the image point and lower semicontinuity of the radius. The same proof works if a pointed rescaling limit contains a bi-Lipschitz cube, with convergence of the finite distance matrices and sufficient room in the normal neighborhood. No density or measure condition on the ambient space is used in this argument.

## 6. Stronger sufficient condition by degree transfer

**Small point inverses suffice.** For n >= 5 there is a number d_n > 0 with the following property. Let Y be an orientable ENR integral homology n-manifold without boundary, of covering dimension n. If there is a continuous map g : D -> Y all of whose point inverses have Euclidean diameter < d_n, then the component containing the image has index one. There is no metric bound on its image, nor any regularity hypothesis on g beyond continuity. Thus in a finite-dimensional classical G-space it suffices to find such a map into a normal open ball. One may take Y to be a sufficiently small orientable open set in any homology manifold.

Here are details. Use a small parameter d>0, to be fixed in terms of n. A map with fibers of diameter < d admits a continuous h : g(D) -> R^n with |hg(u)-u| < d throughout D. Indeed each point of the image has a neighborhood with inverse image of diameter < d by compactness. Take a subordinate partition of unity on the image and average one domain point from each nonempty inverse image. No extension of h to Y is needed. Conversely, an error d implies fiber diameters at most 2d.

### 6.1 Degree without metric control

Take d < 1/100 and let U be the component of Y minus g(boundary D) containing g(D_{1/2}). The latter set is connected and disjoint from the excluded set by the fiber bound. U is open. Put V=g^(-1)(U) and K=g(D) intersect U. The map V -> K is proper. If |hg(u)| <= 1/3, then |u| < 1/2, so the inverse image of the closed 1/3-disk under h on K is compact in U.

The compact-support argument of the coordinating draft admits this direct form. Write Z^+ for the one-point compactification, adjoining an isolated basepoint for compact Z. Collapse the complement of the open 1/3-disk in R^n to infinity, identifying the resulting sphere with S^n by an orientation-preserving radial identification. The sequence

    D/boundary D = (int D)^+ -> V^+ -> K^+ -> S^n

consists of collapse outside V, extension of g on V by infinity, and the composite of h with the radial collapse, extended by infinity. Continuity of the last map follows from the compactness just proved. The composite has degree one by the straight homotopy from hg to the identity before collapsing, since the boundary stays outside the 1/3-disk. In reduced Čech cohomology this factors a generator through H_c^n(K). If the closed subset K of U were proper, the exact sequence

    H_c^n(U minus K) -> H_c^n(U) -> H_c^n(K) -> H_c^(n+1)(U minus K)

would force H_c^n(K)=0. The left arrow is onto by oriented Poincaré duality and naturality for open inclusions on H_0, since U is connected. The right group vanishes by dimension. Thus U=K. Moreover g:V->U has total degree ±1 because its map on compact supports, followed by extension by zero to int D, sends an integral multiple of the generator of H_c^n(U) to a generator. Orient U accordingly. Disconnected sources cause no difficulty since total degree adds their contributions. The degree is preserved on restriction over any connected open subset of U, by restricting the locally finite fundamental class.

Set W to be the component of h^(-1)(open disk of radius 1/3) in U containing g(D_{1/4}). The degree argument also gives proper degree ±1 for h on W to the open 1/3-disk. Indeed the restriction to all components is proper by compactness above and has degree ±1 by the collapse computation. All preimages of 0 are in g(D_d), hence in W. Open components are relatively closed, so properness persists. Choose the orientation for degree +1. A radial homeomorphism of the disk onto R^n, multiplication by 32 on the closed 1/8-disk, now gives a proper degree-one map f on W.

### 6.2 Controlled connectivity by transfer

For |y|+s+2d < 1/5 write E_s=h^(-1)(open B(y,s)) in W, with center y suppressed. The key inclusions are

    g^(-1)(E_s) contained in B(y,s+d) contained in g^(-1)(E_{s+2d}).

Here the middle ball is a Euclidean ball contained in D_{1/4}. Also g maps that whole ball into W. Thus E_s lies in a single path component of E_{s+2d}, using U=K.

For each component A of E_s and the component B of E_{s+2d} containing it, let p:g^(-1)(A)->A be the restriction of g. It is proper of total degree ±1. The composite into B is nullhomotopic by the middle ball. Two consequences are essential.

1. For every abelian group G, H^k(B;G)->H^k(A;G) vanishes in every positive degree. Indeed p^* on ordinary cohomology is injective by the degree formula. For a class a, cap p^*a with the locally finite fundamental class of the source and push forward along p. The projection formula gives ±a capped with the fundamental class of A, which detects a by oriented Poincaré duality. This uses actual open ENR homology manifolds throughout. See Bredon, *Sheaf Theory*, second edition, Chapter V, especially §§9, 13 and 16 for duality, comparison and homology manifolds. Equivalently, on the coefficient sheaf G the unit to proper derived pushforward has a left inverse up to degree, given by the oriented trace.
2. The map pi_1(A)->pi_1(B) is trivial. Take the connected cover of A corresponding to its kernel. It exists since A is locally contractible. The map p lifts componentwise to this cover because its composite to B is nullhomotopic. The lift is proper, since inverse images of compact sets are closed in inverse images under p of their compact projections. For a finite cover of m sheets this forces m to divide 1 by the degree formula. For an infinite cover the lifted degree is zero, since over a fixed point of A only finitely many lifts can meet the image of its compact p-fiber. The original degree is the sum of those local degrees and would also be zero. For this last equality one may shrink an evenly covered neighborhood about the point until the lifted inverse image meets only these finitely many sheets, by properness of p. Thus the cover has one sheet.

For completeness, these two consequences kill all homotopy groups up to n after n enlargements. Take a nested sequence A_0,...,A_n of components for radii s,s+2d,...,s+2nd. The map A_{n-1}->A_n lifts to the simply connected cover of A_n. If the restriction to A_{n-j} lifts to a j-connected space Z over A_n, pass to the homotopy fiber of a map Z -> K(pi_{j+1}Z,j+1) representing the identity on the first possible nonzero homotopy group. Such a map exists by Hurewicz and universal coefficients. Its fiber is (j+1)-connected. On restriction to A_{n-j-1} the obstruction class vanishes by part 1, supplying the next lift. This argument uses CW models, available for ENRs. The final inclusion factors up to homotopy through an n-connected space. Hence every map of a sphere of dimension 1 through n into E_s extends to its ball in E_{s+2nd}. The same holds for the zero-sphere by the component assertion. These statements require only that the enlarged balls fit, for example |y|+s+2(n+1)d < 1/5.

### 6.3 Controlled homotopy

Over the target disk of radius two take j(z)=g(z/32). Then f j is 32d-close to the identity there, with straight homotopy. For the other composite put F=f^(-1)(D_2), compact by properness. We need a homotopy on F between inclusion and g h whose h-tracks have diameter O_n(d).

Use covering dimension at most n and the ENR property to factor inclusion of F, up to a homotopy of h-track diameter < d, through a finite complex N of dimension at most n via maps p:F->N, q:N->W such that h q has oscillation < d on every simplex. Explicitly embed W as a neighborhood retract of a Euclidean space, take a finite sufficiently fine order-(n+1) cover of F and its partition of unity, assign to each vertex a point of the corresponding set, interpolate affinely and retract. Compactness of F ensures uniform closeness after retraction on each simplex, and retraction of the straight segments from each point to its interpolant gives the claimed homotopy. We have |h q| <= 1/16+d on N, since each simplex comes from a nonempty intersection. Applying g h to the first homotopy gives tracks of h-diameter < 3d by |hg-id|<d, entirely inside W.

Homotope q to g h q over N by induction over the prisms simplex times [0,1]. For each simplex choose as center the h q value at one of its vertices. For a vertex the endpoints lie over a disk of radius 2d about that center, so the zero-sphere assertion supplies a path over the disk of radius (2+2n)d. If the prisms of dimension k-1 in the base have been filled with radius R_{k-1} around their respective centers, then on the boundary of a k-simplex prism the data lie over the disk of radius R_{k-1}+2d about its center. The side centers differ by < d and the top and bottom have error < 2d. The k-sphere extension gives radius R_k=R_{k-1}+(2+2n)d. Thus R_n <= (n+1)(2+2n)d. All enlarged disks lie inside the allowable region and the radius-1/8 linear part of f for sufficiently small d depending only on n. Precompose by p and concatenate with the two end homotopies. This gives f-track diameter O_n(d). There is a full buffer around D, as required in §4.

Choose d_n small enough that both bounds are below Quinn's epsilon(n). The corollary then proves the assertion. This argument uses duality to transfer control from a disk whose point inverses are small. Duality by itself would not give the degree-one map or the controlled inverse.

## 7. Dimension five and tests of the other approaches

Theorem 1.1(c) of Quinn 1987 includes dimension five, as do Theorem 1.1 and Corollary 1.2 of Fujioka and Gu. [Quinn 2006, §8](https://arxiv.org/pdf/math/0310277#page=11) distinguishes issues about exotic five-dimensional examples with DDP and full surgery theory from the index-one implication. Our deduction requires neither a surgery classification in dimension five nor a theorem resolving arbitrary four-dimensional links. For n <= 4 see the original references collected in Fujioka and Gu §1.

- The product collar on a normal sphere L gives I(L)=I(X) by locality and multiplicativity. Doubling a normal ball gives the same value. The joint translations in the companion manuscript straighten the diagonal locally in X times X with a fiber modeled on X, so they give only I(X)^2=I(X)I(X). An actual Euclidean normal neighborhood of that diagonal, even after product with Euclidean space, would instead force I(X)^2=I(X), hence I(X)=1 since the index belongs to 1+8Z.
- The [Bryant, Ferry, Mio and Weinberger construction](https://webhomes.maths.ed.ac.uk/~v1ranick/homology/tophom.pdf), introduction, provides compact ENR homology manifolds homotopy equivalent to spheres in dimensions at least six with specified nonunit index. The open cone on such a link is an ENR homology manifold, with index equal to the link's by its open product annulus. This disproves any inference from a single conical chart, even with spherical homotopy type and radial contraction, to index one. It gives no G-space counterexample.
- Quinn 1987 §2 explains the failure of unstabilized Poincaré transversality. A proper map of a cone to Euclidean space induced by a degree-one map of its link to the sphere can have a single inverse point over zero and still have nonunit source index. The small-point-inverse theorem requires uniform control over the entire domain. The codimension-two distance levels of Fujioka and Gu Proposition 3.3 are homology manifolds in Mitchell's theory. Their ENR status and further controlled slices cannot be assumed.

## 8. Status

The packing proof in the combined draft survives the checks in review.md. It supplies a universal positive gap above n in the Hausdorff dimension of every open subset of a hypothetical counterexample. Section 6 supplies a second route, independent of the metric gap. The open step for general n-dimensional G-spaces is to produce just one disk map with the stated small point inverses, or another input giving controlled local degree one. Neither metric sparsity nor such disk maps have been deduced here from the four axioms.

### Additional consequence for limits

A compact Gromov-Hausdorff limit of rescaled admissible balls from nonmanifolds of one fixed dimension n cannot contain a topologically embedded closed n-disk. In particular a topological n-disk in a weak tangent suffices for recognition, with no bound on the modulus of continuity of the embedding or its inverse. To see this, normalize the admissible balls to radius one and realize convergence in a common compact metric space. For an embedding e:D->Y in the limit, triangulate D with mesh tending to zero, transfer finitely many vertex images to the approximating balls, and interpolate by the geodesic coning in §1. The diameters of each simplex's vertex images tend uniformly to zero by uniform continuity of e and Hausdorff convergence. Coning thus gives maps into the concentric open normal balls of radius two converging uniformly to e in the common ambient metric after extending that metric to the radius-two balls by gluing along the original closed balls. Since e is an embedding of a compact disk, the minimum of d(e(u),e(v)) for |u-v| >= d_n is strictly positive. Eventually every point inverse has diameter < d_n, contradicting §6. The same proof applies to a compact disk in a pointed limit of blow-ups whose extension radii in the rescaled units tend to infinity, by working in a bounded region containing the disk. In particular neither rectifiability nor linear coordinates on the limiting disk are needed.

Even compactness of the whole pointed limit can be dropped. If the disk embeds into a metric ultralimit of such blow-ups, fix a triangulation fine enough that the oscillation of e on every simplex is below c/(20(n+2)), where c is the positive separation for pairs at distance at least d_n. Representatives of its finitely many vertex images satisfy all mutual distance inequalities to error below c/(20(n+2)) simultaneously on a set in the ultrafilter. Also take the rescaled extension radius larger than one hundred times the bounded radius containing those representatives and c. Coning maps each point within 2(n+1)c/(20(n+2)) of any vertex of its simplex. For pairs in the domain at distance at least d_n the chosen limit vertices are at distance at least c-2c/(20(n+2)), so the interpolated points in the approximating space are distinct by the triangle inequality. Again §6 applies. This version only needs the finite distance matrices of the embedded disk to be approximable arbitrarily closely, within normal neighborhoods with room for coning.
