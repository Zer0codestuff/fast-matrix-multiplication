# D1208 — no atom loss on the ordered physical-gauge closure of the scalar D887 chart

**Claim.** Work in characteristic zero and use the exact labelled 48-product
five-parameter scalar D887 family, with its three independent physical
vertex gauges allowed to be arbitrary Laurent matrices. Along any Laurent
arc in the chart (the denominators are nonzero on its generic point), if all
48 labelled product tensors have finite limits, **none vanishes**. More
precisely every limiting factor has the same physical matrix rank as in the
generic chart: 1 in the 32 exterior slots and 2 in the 16 remaining slots.
Reciprocal factor re-expressions do not change this statement about product
tensors.

The obstruction is stronger than “some symbolic denominator has a pole.”
One apparent divisor really is removable, including after arbitrary
ramified approach. A remaining divisor with finite exterior traces,
v=∞, genuinely cannot be crossed atomwise: there is a unique lattice
preserving the 32 exterior atoms, and all 16 remaining atoms are polar in
that lattice. No claim concerns simultaneous packet replacements,
cancellation between different product tensors, the entire DPS solution
variety, or a new general rank bound.

## Gauge- and rescaling-invariant data

At vertex a and slot h write the channel factors as L_{a,h},R_{a,h}.
The physical leg at a is L_{a,h}R_{a+1,h} in cyclic trace order.
For h<32, the rank-one self-contraction R_{a,h}L_{a,h} is a nonzero
constant. A cyclic product of any list of cross-contractions
R_{a,i}L_{a,j} in one vertex is an actual polynomial invariant of the
listed full product tensors, up to fixed nonzero scalars: connect the
channel indices in that cycle at vertex a, and connect the indices
of each slot to itself at each other vertex. This construction cancels
individual rescalings as well as all three physical gauges. It is
legitimate to infer regularity of these functions when only the 32 full
exterior products, not their displayed factors, are known to be regular.

D1192 uses exact re-expanded linear combinations of just two-slot cycles
and the constant. At each outer vertex it reads off u,
1/(u+1), and 1/(u−2v±1); the middle vertex reads off u
and 1/(u+1). Hence u is finite and these denominators are units
whenever the exterior limits exist. At outer finite v, D1196 excludes
the remaining true divisor u+2v+1=0: 12 two-slot cycles have a pole
there and their specialized numerators have gcd u+1. With u+1
already a unit, some numerator remains nonzero at every point of the
divisor, so a pole survives any approach to it. The only other finite
denominator divisor is u−v+1=0.

## The exterior-lattice lemma

Let 𝒪 be the valuation ring and t a uniformizer, after any
allowed ramification. In a reference physical lattice Λ suppose
the 32 rank-one channels have integral vectors L_j,R_j spanning
Λ, Λ* over 𝒪, nonzero constant self-pairings,
and a strongly connected directed graph of unit contractions
R_iL_j (edge i→j). Such reference choices can include reciprocal
rescalings of each local pair; they do not change the full physical atom.

In any other candidate lattice Λ′, let (alpha_j,eta_j) be the
content valuations of L_j,R_j. Exterior-atom regularity means that the
sum of all six content valuations for each slot is nonnegative. At
each vertex αⱼ+βⱼ≤0 because RⱼLⱼ is a unit.
Thus in fact (alpha_j+eta_j=0) separately at every vertex and slot.
A unit edge imposes αⱼ+βᵢ≤0, hence
αⱼ≤αᵢ. Strong connectivity makes all the
αⱼ equal to one c at that vertex. As
t⁻ᶜ Lⱼ ∈ Λ′ and tᶜ Rⱼ ∈ (Λ′)*, the two
spanning conditions imply both inclusions
t⁻ᶜ Λ ⊆ Λ′ ⊆ t⁻ᶜ Λ.
Thus the lattice is unique up to homothety. Changing by a cyclic
triple of homotheties and integral invertible bases does not affect the
product valuation or the ranks of regular leading physical factors.

## Certificates for all possible branches

* **Ordinary finite points:** D1206 checks a single 32-vertex SCC using
  contractions which are units on the entire localized chart. At each
  vertex the leading minors on slots 0,1,2,3 are units on both sides.
  D1191 verifies all local rank-one/two full minors over the localized
  polynomial ring. The reference lattice is the literal basis, and
  each product remains nonzero in all allowed physical lattices.
* **Apparent finite line u−v+1=0:** use s=u−v+1, w=v.
  The remaining conditions imply w≠0,−2 at its special point.
  D1204 constructs a reference basis from rescaled slots 0,1,2,3 and
  records exact reduced denominators in Q[w,s] with leading
  coefficients units in Q[w,1/w,1/(w+2)].
  The leading R minors generate the unit ideal there; the
  32-vertex unit graph is strongly connected. Every one of the
  16 local rank-two slots has sum of L/R orders zero and
  both leading channel matrices full rank 2 (verified using gcds of
  maximal minors). These localized leading conditions apply to any
  formal approach, with s(t) and w(t) having the stated
  residues, not just a generic transverse line.
* **Infinite outer v:** use s=1/v,w=u, now w≠−1.
  D1202 supplies the same exterior-lattice certificate, with both
  vertices having a single SCC; right maximal-minor gcds w+1
  and (1), respectively. For every one of the 16 interior slots,
  the sum of orders is **−1** in s at each diverging vertex.
  Leading local ranks (L,R) are (1,2) at vertex 0 and
  (2,1) at vertex 2, uniformly over Q[w,1/w+1].
  If only one vertex diverges, its deficient leading channel is paired
  on the corresponding edge with a full channel; products do not
  cancel internally. If both outer vertices diverge the three leading
  physical channel products are respectively (1 with 2), (2 with 1),
  (2 with 2), also all nonzero. Hence each interior product has the
  strictly negative sum of the orders at the diverging vertices,
  counted with their actual ramification. This case is impossible for
  an atomwise limit, even though its whole residual tensor can be finite.

For finite regular/removable combinations, adjacent leading full-rank
channels multiply to a matrix of rank exactly the slot channel count.
In particular the apparent line is not a concealed product loss.
The entire proof only uses homogeneous contractions, DVR lattices,
and exact Laurent or polynomial operations, not numerical experiments
or speculation about an optimal factorization of the residual.

## Replays (SHA256)

* D1192 balanced-invariant linear combinations
  `049a64215753e4686c686ca3daebbfe08af7b667d99f7f7fd87dd0f8fb8aa088`.
* D1196 true-divisor numerators
  `d6dd0ee91c43a20d18ebd33885de49fb7de533641f0bc6af004eccde17dc1105`.
* D1191 channel inverses
  `64309f783e898e1fa41e1622b07babd33a002afbebd2c6969e4ffad9088115e1`.
* `verify-D1206-DPS48-D887-regular-exterior-lattice.json`
  `144570aa52d1303138d2b944f319b3b02163b2d15c184511b80d424e5f22e5ac`.
* `verify-D1204-DPS48-D887-finite-removable-guard.json`
  `b71d3fb205db04388905a6f6ba3e1179a53f6b64ab87fd5046e8acc7767bb77b`.
* `verify-D1202-DPS48-D887-infinity-unit-guards.json`
  `1c3472d860f7ff1c971c640a316d503ce94defe3e751e31cebf2e98126e22771`.
