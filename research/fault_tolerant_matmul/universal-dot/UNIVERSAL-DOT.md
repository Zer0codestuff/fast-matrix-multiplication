# Fixed fault protection for dot products over arbitrary rings

Let a product query return the product of a left linear form and a right linear form. The query forms are fixed before any answers arrive. Up to f returned products may be changed arbitrarily. Additions, negations and equality are reliable. The target is the ordinary length-n dot product, with the left factor always multiplied before the right factor.

For any fixed f, there is one characteristic-independent family using

    2n + O(n log(f+1)/sqrt(log n) + f sqrt(n))

product queries, with no division and no field-size requirement. The bound also applies when log(f+1)=o(sqrt(log n)). Over F₂, every fixed one-fault circuit in the unrestricted bilinear measurement model needs at least

    N >= 2n + sqrt(N/6).

Thus the universal fixed count is 2n+o(n) for fixed f, but the additive gap remains polynomial: with one fault the exact adaptive optimum over F₂ is 2n+1. Both bounds allow replacing every formula for the original dot product. The decoder in fact recovers every coordinatewise product, not just their sum. The same leading constant is optimal for that larger output, since its sum is the dot product. This is not a reduction in fault-free scalar rank.

## Signed Boolean-cube construction

Take t=floor(log₂(2f)), h>=t+1 and choose h so that h-t-1 is even. Set d=(h-t-1)/2. Index the data by subsets of [h] of size at most d. These are n_h=sum_{j<=d} binomial(h,j) points of the Boolean cube.

Given arbitrary ring-valued data a_S on these points, there is a unique multilinear polynomial p of degree at most d taking those values there. Its coefficient at T is

    p_T = sum_{S subseteq T} (-1)^(|T|-|S|) a_S.

Interpolate the right data independently as q. Evaluations use only additions and negations. For each cube point g, query p(g)q(g). At the input points these products are the summands of the dot product. The coefficients in the interpolation are integers and the product keeps the left/right order, so the construction works in noncommutative rings.

For any monomial g_Q of degree |Q|<=t, the following checksum of the correct query list is zero:

    sum_g (-1)^|g| g_Q p(g)q(g) = 0.

Reduce the Boolean variables by g_i²=g_i. Every monomial in the summand has degree at most 2d+t=h-1. It misses some coordinate, so pairing g across that coordinate cancels the integer signs. The signs are necessary in general characteristic. In characteristic two they can be omitted.

### Distance and decoding without division

For any additive abelian group, a nonzero vector e on the cube whose moments

    sum_{g containing Q} e_g = 0      (|Q|<=t)

all vanish has at least 2^(t+1) nonzero entries. At t=0 a single nonzero entry cannot sum to zero. At t>=1 split on a coordinate where the support has points on both sides. The moments that contain that coordinate give vanishing moments through degree t-1 for the one side. Subtract them from those that do not contain the coordinate to get the same conclusion for the zero side. Both sides are nonzero and the induction doubles the support lower bound. If a nonzero support had no splitting coordinate, it would be a singleton, already excluded by the constant moment. Signed moments have the same distance after absorbing each sign into its error.

Omit k=2^(t+1)-2f-1 high-weight queries outside the input points whenever there are that many. Pad their responses with zero, producing k errors at known erasure positions and at most f errors at unknown positions. Two candidate error lists would differ on at most 2f+k<2^(t+1) positions, so they cannot have the same syndrome. Recover the signed errors, undo the signs, and sum the corrected products at the input points.

To implement decoding with no division, enumerate candidate supports of up to f unknown positions, union each with the erasures, and solve its integer moment equations. On a given support of size less than 2^(t+1), split it on a varying coordinate. The smaller side has size less than 2^t, so solve it first from the localized degree-(t-1) moments. Subtract it; the larger side has the original degree bound with one fewer ambient coordinate. The singleton solves from the zeroth moment. Finally check every moment against the reconstructed list. This procedure uses only trusted addition, negation, and equality, and is polynomial time for constant f. For f=1, with no puncture, the zeroth moment gives the signed error and the singleton moments give its location directly.

Examples with puncturing:

| f | h | dot length | product queries | coordinate repetition |
|---:|---:|---:|---:|---:|
| 1 | 6 | 22 | 63 | 66 |
| 1 | 8 | 93 | 255 | 279 |
| 1 | 10 | 386 | 1023 | 1158 |
| 2 | 7 | 29 | 125 | 145 |

The upper bound follows from the elementary central binomial bound max_j binomial(h,j)=O(2^h/sqrt(h)). The gap 2^h-2n_h sums at most t+1 central levels, so it is O((t+1)2^h/sqrt(h)). For arbitrary n choose h of the proper parity near (log₂ n)/2. When t=o(sqrt(log n)), a block has n_h=Theta(sqrt(n)). Run the circuit on complete blocks and directly repeat the products on the fewer than n_h remaining coordinates, 2f+1 times each. Each block corrects any f faults, so their sum does too. The full blocks contribute O(n(t+1)/sqrt(log n)) excess, and the last part costs O(f sqrt(n)). For fixed f this gives 2n+o(n), matching the leading lower-bound constant 2.

## A square-root lower bound without balanced parity

Consider any fixed one-fault list over F₂ in the bilinear linear-extension model. In this model the input pair tensor can be arbitrary. It is also necessary for a construction that works over all associative rings, since suitable matrix-algebra blocks can realize arbitrary pair tensors. The assertion here is not a constraint on algorithms that can apply nonlinear tests to their raw inputs.

Write each rank-one measurement dyad as a_i b_i^T and let A,B have those columns. For a scalar dot product the target is I_n. One-fault correction is equivalent to being able to represent I_n after any two measurement coordinates are erased. Discard inactive positions, meaning positions zero in every representation, and zero dyads. Write the reduced length N=2n+s; the final bound is increasing in N and therefore extends to the original length. Let K={k: A diag(k) B^T=0}, and fix x with A diag(x) B^T=I_n. The representations are x+K.

Each parity coordinate functional k↦k_i is nonzero: otherwise erasing i would force every representation to have zero there. If two parity coordinate functionals are identical, then x_i=x_j, since erasing both gives a representation with both coefficients zero. This applies to every repetition of the same parity functional.

For a representation z=x+k, write S for its support, P_z for diag(z), and M=B^T A. Then

    D(k) = P_z (I_N-M) P_z

has rank |S|-n. On S the submatrix M_{S,S}=B_S^T A_S is an idempotent of rank n because A_S B_S^T=I_n, and D(k) vanishes outside S. Each entry of D(k) is a polynomial of degree at most two in the coordinates of k. Its sum on all eight indexed corners of any affine binary 3-cube is zero, including degenerate cubes. Subadditivity of rank gives

    rank D(k) <= sum_{nonempty J subseteq {1,2,3}} rank D(k + sum_{j in J} u_j).

Choose u_1,u_2,u_3 independently uniformly in K. Each term on the right is uniform over K, so rank D(k)<=7 E[rank D(k)] for every k. Each active coordinate has probability 1/2 of appearing in z, and therefore E[rank D(k)]=s/2.

Let F(k)=N-2|S|=s-2 rank D(k). Then E[F]=0 and -6s<=F<=s. Multiplying the two nonnegative differences s-F and F+6s and averaging gives E[F²]<=6s². On the other hand F is the sum of the signed characters (-1)^(x_i+k_i). Distinct nonzero parity coordinate functionals give orthogonal characters; identical functionals have identical signs. Consequently

    E[F²] = sum_{nonzero parity characters gamma} multiplicity(gamma)^2 >= N.

Together these yield s>=sqrt(N/6). The estimate does not require the all-ones vector to belong to K. In the balanced subclass, all ones is in K and the simpler bound s>=sqrt(N) still applies. For f faults, puncture 2f-2 positions first and apply the one-fault result to the remaining list.

The adaptive comparison follows by computing each dot summand twice. A mismatch locates the only possibly corrupted pair, so one further product resolves it. The adaptive lower 2n+1 is the one-erasure lower 2n for a detector followed by the indistinguishable-prefix argument in the adjacent unrestricted packet. This proof applies even after a redesign of the underlying products. The exact fixed additive order between sqrt(n) and n/sqrt(log n) remains open in this packet.

## Reproduction

Run `python3 -B verify.py`. The replay checks every coefficient of the signed moment tensors on three cube sizes, verifies the information-point encoders, corrects deliberate noncommuting matrix faults over Z, Z/6 and F₂, and audits the degree-two cube-rank argument on unbalanced binary circuits. The universal construction and the lower-bound calculation are separate.
