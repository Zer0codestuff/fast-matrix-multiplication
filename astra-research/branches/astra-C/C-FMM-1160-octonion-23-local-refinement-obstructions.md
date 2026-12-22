# C1160 — exact local rigidity of the octonion 23-term border construction

Scope: characteristic-zero local restrictions on refinements of C1157, not a lower bound 23 for the octonion tensor. Exact standard-library replay `verify_C1160_octonion_local_compression.py`; outputs `C-FMM-1160-EXACT-LOCAL-OBSTRUCTIONS.json`. The separate C1158 and C1159 numerical scouts are diagnostics only.

## 1. No nearby central-chart exactification, and sharp order of that chart's error

Write `P` for the C1157 orbit sum; `A,D,F` for its three factor triples and `Q` for its invariant fixed remainder. Allow all 72 entries of A,D,F and all 8 entries of an arbitrary tensor on the fixed 2-by-2-by-2 sector to vary. Put

```
Phi(A,D,F,Q) = P'_A(D)+P(F)+Q,
G(t,A,D,F,Q) = Phi(A,D,F,Q) + t^2 P(D).
```

This is exactly the signed centered pair, a regular orbit and a fixed remainder, with the original 16 factor absorbed in the target `16 O`. For real or complex parameters close to C1157 and all sufficiently small nonzero t, `G` cannot equal `16 O`. More precisely, locally `||G−16 O|| >= c |t|^2` in a fixed coordinate norm. Arbitrary fixed remainder is admissible in this obstruction; no artificial constraint that its two dyads retain their literal gauges.

The 74 invariant coordinates are represented by lexicographically least elements of the simultaneous 7-cycles on triples. The replay computes the exact 74-by-80 Jacobian of Phi at C1157, rank 69 over Q, and an integer covector annihilating the Jacobian and nonzero on P(D). The augmented rank is 70 modulo 1009 (also follows over Q from the exact covector). Its kernel has dimension 11 and consists entirely of infinitesimal gauges that actually integrate in the full chart, including t:

* A leg scales by s_i, D leg by s_i/S, and t by S with S=product s_i. This acts trivially on G.
* Multiply the i-th factors of the plus and minus rank-one orbits by exp(± t c_i), respectively, with sum c_i=0. Take the averages and the divided differences of the two new factor triples to define A',D'. The latter extend analytically at t=0, where A'=A and D'_i=D_i+c_i A_i. Each complete term is unaltered.
* Rescale the three F legs with product 1.
* Apply the connected orbit of triples of endomorphisms commuting with the cyclic action and stabilizing the octonion tensor. The Lie algebra is computed as the kernel of the infinitesimal action of the three 10-dimensional centralizers, i.e. rank calculations on exact integer matrices. Each kernel direction exponentiates to an actual stabilizer, since exp of the total infinitesimal action fixes O and preserves the 2-by-2-by-2 fixed sector. Its tangent vectors in the parameter space are obtained by acting on A,D,F,Q. Including the seven preceding internal directions gives rank 11, and all are checked to kill the Jacobian.

Take a complementary affine section of dimension 69 in the 80 parameters, through the C1157 point. The implicit function theorem for applying 11 independent gauge directions moves every sufficiently nearby point into this section, with the parameter t changed by a nonzero bounded factor close to 1. Stabilizer directions change the residual only by bounded invertible maps; all internal directions leave it unchanged. Choose 69 independent output coordinates of the section derivative. Solving their zero equations on the section gives a unique analytic candidate z(t) through the origin, with z(t)=O(t^2) because the equations depend analytically on t^2. The exact covector on the remaining residual is t² times its nonzero evaluation on P(D) plus O(t^4). In a small fixed neighborhood, a point whose residual is Delta lies within O(Delta) of z(t) by the same uniform local inverse. This proves the claimed lower bound and excludes all exactifications in this chart, not merely even Taylor deformations. It does not exclude other 23-term charts or 22-term approximants unrelated to C1157.

## 2. Tangent subpackets of one to five sites cannot be compressed

The seven cyclic translates of each A leg are independent by the Fourier values (alternatively take a 7-row minor modulo 1009). In their independent mode bases the tangent block is the sum of terms with supports `(j+2,j,j)`, `(j,j+4,j)` and `(j,j,j+1)` modulo 7. Let `J_S` retain exactly sites S. Its border rank is 2|S| for 1<=|S|<=5. Upper bound: ordinary tangent central difference at each site. Lower for 1–4: complete orbit reps under cyclic translation and doubling coupled with mode rotation; direct flattening or Koszul rank of a 5-dimensional wedge slot at degree 2, per dyad rank at most 6 (each saved rank is strict enough). For five sites every missing pair lies in a single such orbit, so delete labels 0,1. The physical shape is 7×7×6.

Suppose this five-site tensor had geometric border rank at most 9. Use constant integral linear combinations of its six slices, fixed in the certificate. The base slice is invertible, so normalize by its inverse. Each approximating ordinary decomposition has at most nine columns, and for a dense set in its parameter space all base-slice coefficients are nonzero. After absorbing those coefficients, write the normalized slices `U D_i V` with `UV=I_7`, diagonal D_i, and `im(I−VU)=ker U` of dimension at most two. The commutator of slices i,j has image contained in `(U D_i ker U)+(U D_j ker U)`. Seven chosen commutators with common i all have rank at least 4 by reduction modulo 1009, and under the hypothesis have rank exactly 4. In nearby approximants the same nonzero minors force rank exactly 4, so their images each contain the full two-dimensional `U D_i ker U`. The containment persists in the limit by the proper incidence of a two-plane in the Grassmannian, restricting to the open where the commutator ranks are four.

But the intersection of those seven limiting images is zero. Indeed use the block linear system `x=W_j y_j` for all seven commutators, shape 49×56. Its rank is at least 35 by the integral-modular certificate (the inverse determinant is a unit mod 1009); subtracting the 21 guaranteed parameter-null dimensions leaves no common x. Contradiction. Thus a site-disjoint refinement of the tangent part can save a product only if a block of at least six sites is recompressed. The finite-and-fixed nine products separately cannot be cut to eight: an invertible 8×8 base slice and a normalized commutator of rank at least two rule out rank/border rank eight.

Scope of all three obstructions: independent subpacket replacements or the specific centered parameter chart, not arbitrary 22/23-term octonion decompositions. No publication.
