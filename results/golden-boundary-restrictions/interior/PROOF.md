# The interior cyclic boundary: unequal retained dimensions and finite residue bounds

For matrix size N retain independent arbitrary subspaces of dimensions
k_XY, k_XZ, k_YZ in the three modes. Their normalized sizes are
r_XY=k_XY/N² and analogously. Write

    M_X = r_XY*r_XZ + r_YZ - 1,
    M_Y = r_XY*r_YZ + r_XZ - 1,
    M_Z = r_XZ*r_YZ + r_XY - 1.

Fix a compact subset of (0,1)³, and require the density triple to belong
to it. If all M are positive and D=max(1,N² min M), the minimum exact
rank satisfies

    log_N minimum rank ≥ f(log_N D) - o(1),   f(v)=(1+v/4)².

There is a matching upper when D≥N. There is also a matching upper
below that scale whenever an orientation attaining the smallest
cyclic margin admits a near-integer template as quantified in §3.
This is an extension of the all-equal sharp boundary theorem; it
does not assert a result at a degenerate boundary with some density
tending to zero or one, or an unrestricted ordinary rank record.

## 1. The exact and stable weighted boundary structure

All graph notation and weighted editing follow the
[golden-book proof](../golden/PROOF.md). Let the limiting
density triple be (γ,β,α) in slots XY, XZ, YZ. Suppose all three cyclic
margins are nonnegative and at least one zero. If the X-margin is zero,
the X-unsplit template has Y1 of mass γ and Z1 of mass β.
The other two nonnegative margins imply

    γ(1+β) ≥ 1,    β(1+γ) ≥ 1.

In the open density cube both β and γ are therefore strictly above
1/2. The incident score weights (β,γ,1) have these properties:
an X vertex's template neighborhood has value 2βγ, strictly
larger than either one-sided value β or γ; a Y vertex's two
template choices both have value 1, since β + (1-β)=1,
and the same holds in Z. The compatibility lists remain exactly
as in the golden proof.

Every triangle-free weighted graph with exactly the boundary
density triple is a full C5 template in some active orientation.
To see this, run Bondy's Pareto reduction as before: a strict
increase of any coordinate of the density triple would increase
every zero margin to positive, so each density is preserved.
Collapse degree-comparable vertices in a terminal 2×2×2 core as
in the golden proof. A singleton in any part forces the corresponding
margin to be nonpositive; monotonicity and saturation force it to
be zero and the core to be the template. The all-perfect-matching
case is impossible by the same parity of order reversals.

In the remaining core case, label the two vertices in part Y by
y0 and y1 so y0 has no neighbor in Z. Let b be the mass of y1, and
a,c the masses of its respective neighborhoods in X,Z. Use the
notation α for YZ, β for XZ, γ for XY in this immediate labeling,
even if X will not be the eventual unsplit part. The bounds are
α=bc, β≤1-ac and γ≤1-b+ba. The combination appearing in the proof
of [Bondy et al., Theorem 3](https://perso.ens-lyon.fr/stephan.thomasse/liste/triangle.pdf)
is

    c(1-b)(αβ+γ-1) + b(1-c)(γα+β-1)
       ≤ bc(1-b)(1-c)(a(c-b)+b-1).

If b,c are strictly between zero and one, the last factor
is a convex combination of b-1 and c-1 and is strictly negative.
This contradicts both margins being nonnegative. Since α>0,
the remaining possibilities are b=1 (a singleton), or c=1.
In the latter case α=b and

    γ + αβ ≤ 1-b+ba + b(1-a) = 1.

The opposite inequality already holds, so the Z-margin is zero
and both elementary edge bounds saturate. All Z vertices have
the same neighborhoods: y1 and the complement of the
X-neighborhood of y1. This is exactly the Z-unsplit template.
The parity and singleton arguments also cover cores with zero
weights by discarding those vertices.

Undo all reweightings using the same three lists of possible
supports and the strict/tied scores above. This works with
vanishing edit error, since dropping group neighborhoods of
mass at most the square root of the edit error costs o(1) per
vertex. The limiting weighted score is its maximum; any deficit
to a full chosen neighborhood costs a positive constant per unit.
On a compact density set the witness can be fixed by a subsequence;
other than the finite terminal cores there is no graph limit or
regularity assertion in this lifting step. Thus triangle-free
graphs with densities converging to such a boundary triple are
o(1) by weighted edit from the indicated C5 templates.

## 2. Uniform books and the rank lower

In the fixed compact density regime, a strictly cyclic graph has
some book with at least cN triangles for a positive constant c
depending only on the compact set. Otherwise triangle removal on
a sequence with max book o(N) gives a limiting cyclic boundary
point of that compact set; if all limiting margins were positive,
Bondy's criterion on the cleaned graph would already contradict
triangle-freeness. Use §1 to obtain a template with fit error
o(N²). The good--good forbidden-edge argument and bad-vertex
degree-score bound of the golden proof apply verbatim with
old scores (β,γ,1) and final scores (z,y,1) in the active branch.
All template group masses are positive constants; the one-sided
gap 2βγ-max(β,γ) is positive. The final weighted deficit dominates
total edit L, and the quadratic surplus is O((L/N²)²). Thus at
least the oriented cyclic inequality for that template fails,
contradicting strict cyclicity. This proves the claim by
compactness of the triples.

Deleting h edges changes each cyclic margin by at most 3h/N²
(a sum of products of numbers in [0,1], each coordinate
decreases by at most h/N²). Delete all books whose current
size in the original graph is at least cN. At least
N² min(M_X,M_Y,M_Z)/3 edges had to be deleted; at least one
exists. Thus some pair contains Ω(D) such edges. The
[torus and same-type untwisting proof](../golden/PROOF.md)
needs only that count plus Ω(N) codegree and therefore gives
the displayed rank lower bound, unchanged.

## 3. Integer chart and sufficient criteria for a matching upper

Choose an orientation attaining the minimum, say X. For any
integers u,v in [0,N], use the X-unsplit template with the
Y1,Z1 group sizes u,v. For the desired cardinalities the
three positive deficits are exactly

    d_XY = max(0,k_XY-Nu),
    d_XZ = max(0,k_XZ-Nv),
    d_YZ = max(0,k_YZ-(N²-uv)).

Excess edges can be deleted independently before solving. If
u and v approximate r_XY N and r_XZ N within one, their
missing blocks are macroscopically large. The exact upper cost
is the sum of at most three restrictions of ordinary
<N,s,s>, with s the ceiling of the square root of the largest
nonzero deficit (or side N at endpoint scale). For floors
that deficit is at most max(N-1,N² min M), proving the general
upper. In particular, put

    K = min over u∈{floor(r_XY N),ceil(r_XY N)}
                  and v∈{floor(r_XZ N),ceil(r_XZ N)}
             max(1,d_XY,d_XZ,d_YZ).

The upper is f(log_N K)+o(1). If K≤D·N^{o(1)}, it
matches the lower even for D<N. In particular if both incident
desired cardinalities are multiples of N, then K≤D (in fact
K=D in the strictly cyclic region with positive integer surplus).
If an incident cardinality is within O(D) of an integer
multiple of N on either side, round toward that multiple;
if both are, all deficits are O(D), so the exponent is sharp.
The symmetric Fibonacci result is an instance, not the only
small-residue sharp family.

This note bounds the true minimum over arbitrary linear spaces
from both sides, but does not assert optimality of the particular
four-chart integer minimization when K is much larger than D.
The cyclic threshold and core reduction are prior art; the
uniform book amplification, its shape consequence and the
specialized small-residue matching are the contributions here.
