# Closed anisotropic rank law above the cyclic boundary

Let ordinary rectangular matrix multiplication have three physical
side exponents a≥b≥c>0, with side sizes
N^{a+o(1)}, N^{b+o(1)}, N^{c+o(1)}. Prescribe three retained linear
dimensions, one on each pair-factor. Let p_XY,p_XZ,p_YZ be those
dimensions divided by their ambient pair dimensions. Suppose all
three pair fractions stay in a fixed compact subset of (0,1)³, and
all cyclic margins p_YZ+p_XY p_XZ−1 and its cyclic rotations
are positive. Put Δ equal to their minimum. If

    Δ = N^{-s+o(1)},      0≤s<c,

the sharp asymptotic exponent of the minimum exact rank is

    Ω_F(a−s,b,c)                         if 0≤s≤a−b,
    Ω_F((a+b−s)/2,(a+b−s)/2,c)            if a−b≤s<c.

Equivalently reduce the two largest physical logarithmic side
lengths by total s, leveling the largest first, and retain the
smallest physical side unchanged. The optimum is attained up to
subpower overhead over every fixed field, with exact coordinate
algorithms and an unrestricted lower bound on oblique retained
spaces. No unrestricted ordinary matrix multiplication record
is asserted. The full integer/profile result is separate and still
applies at or below the rounding scale s=c.

## 1. Rectangular books above the boundary

The [compact interior book theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/4a6179454c56bdbad92ef077305676988100f4a5/results/golden-boundary-restrictions/interior/PROOF.md)
for equal physical part sizes implies the normalized version for
arbitrary sizes. Clone vertices to a common part size L that is a
multiple of all original sizes. Each pair density is unchanged;
the book size of a cloned edge, divided by L, is precisely the
original book size divided by the original opposite part size.
The equal-part theorem therefore gives one book with at least a
fixed fraction of its (possibly very unequal) third part. No
triangles or edges of the original graph are created by the argument.

If each pair fraction of edges carrying such a normalized book were
o(Δ), deleting them all would preserve all three positive margins,
since each margin is Lipschitz with constant at most three in the
maximum density deviation. Moreover the cleaned densities would
stay in a compact subset of (0,1)³. Apply the normalized book
theorem for that slightly larger compact set from the start. The
cleaned graph would have no such large normalized books,
contradiction. Thus some pair contains Ω(Δ) of its full capacity
as marked edges. The constant is uniform on the given compact
domain. The argument works also at Δ bounded away from zero, by
deleting a sufficiently small fixed fraction in the same compact.

Pivoting from an oblique restriction to a coordinate graph costs
only subexponentially in tensor powers, as in the radix torus:
the graph tensor's asymptotic rank is no larger than the original
exact rank. In its heavy pair, choose uniformly among marked
edges and then among h of the third neighbors on each edge, where
h is a fixed positive fraction of the opposite part. The
[sequential conditional type lower](../profile/PROOF.md#2-an-entropy-shape-bound-for-one-box)
produces separate entropy lengths. They sum to
a+b+c−s in normalized logarithms; the opposite coordinate retains
its full exponent; and the other two logs are no larger than their
actual pair-axis exponents. Continuity and convexity give a
lower bound at least the ordinary Ω of the most balanced feasible
split of that pair's log area. This lower bound uses no assumed
common intersection of different marked neighborhoods.

## 2. Why the largest pair is the cheapest one to reduce

Let S=a+b+c−s. For a fixed pair, the logarithms allowed in that
pair sum to its original sum minus s, while each lies within
its original cap. The minimum of the convex symmetric Ω is
achieved by clipping the equal split to those two caps.
For the pair a,b, write the two reduced logs as A,B.
If a−s≥b they are a−s,b. Otherwise they are both
(a+b−s)/2. The sorted triple (A,B,c) is majorized by
**every** feasible triple obtained with b or a unreduced instead.

Indeed, if A≥b, then A=a−s is a lower bound on the largest
coordinate of any alternate triple, since its largest
original coordinate a lost no more than s. If A≤b,
the largest retained coordinate in our choice is at most b,
whereas an alternate choice freezes b or a. For the smallest
coordinate, if B≥c then our minimum is c and an alternate
minimum cannot exceed c. Otherwise A=B<c; either alternate
choice freezes ≥c and leaves two coordinates with total at
most 2B, so its minimum is at most B. All triples have the
same sum S. The majorization inequalities on both end
coordinates prove the claim. Symmetric convexity of Ω now
gives the stated lower in both cases, regardless of which pair
the large books occupied.

## 3. Exact matching construction

Choose a cyclic orientation realizing the smallest positive
margin Δ, for example the branch p_YZ+p_XY p_XZ−1.
Decrease only the retained cardinality of the pair of the two
largest physical axes, by O(Δ) times that pair's full capacity,
so the selected margin becomes negative by Ω(Δ). This is
possible with a constant depending only on the compact
density range, since the derivative in the decreased coordinate
is either 1 or one of the other positive densities. Round the
new cardinality down. When Δ tends to zero the new pair
fraction remains positive. If Δ is bounded away from zero,
the complete ordinary product already gives the matching
exponent at s=0 and no decrement is needed.

In the chosen X-unsplit orientation, take Y1 and Z1 of
sizes ceil(p_XY y) and ceil(p_XZ z), with the **modified**
fractions. Use all X–Y1 and X–Z1, and all YZ except Y1×Z1.
This contains exactly as many positions as needed or more
in every pair: rounding the two group sizes up reduces the
normalized YZ capacity by O(1/y+1/z)=o(Δ), so the strict
negative margin still pays for it. Trim each surplus
independently, getting a zero coordinate subproduct at
the modified cardinalities. Every original missing template
block is macroscopic on both physical axes. Add the deficit
of the one modified pair inside a clipped balanced rectangle
of its required area. Its maximum admissible side lengths
are the corresponding macroscopic unused groups, which do
not change their logarithmic caps. The difference between
the final tensor and the zero core is an exact restriction
of one ordinary rectangle, with the unchanged third side.
Uniform fixed-grid padding gives its exact rank upper at the
stated exponent.

For a square a=b=c=1 this reduces to
(1+(2−s)/4)^2, the known balanced boundary law.
The new statement includes extreme unequal aspect ratios and
shows that even if the graph has large books in another
orientation, the optimal upper always pays in the two
largest physical axes in this continuous margin regime.
The known rectangular formula is applied, not reproved.

Use the checksum and replay commands in the package README.
