# D1221 — ordered Laurent rigidity of the noncentral DPS 336 chart

**Claim.** Over a characteristic-zero Laurent-series field, evaluate D887
independently at the physical vertices in commuting pairs of 2×2
matrices U,V (one U at the middle vertex), with all prescribed
denominators invertible at the generic point, as in D1054. At each of
the 32 exterior slots fix the standard seven-term Strassen refinement
(or a refinement obtained by independent integral unimodular inner
vertex gauges). In the 16 remaining slots allow any exact inner
seven-term formula, including Laurent reparametrizations. Also allow
arbitrary three physical GL₈ Laurent gauges. If all 336 ordered scalar
product tensors have finite limits, none vanishes.

This is not a statement about generic mixed 336-term formulas where
the 48 inner subtotals may change, nor about recompressing several
slots together, replacing the exterior refinements by unrelated
unbounded gauges, or the minimum dense 8×8 rank.

## 1. Exterior scalar anchors force operator regularity

Write the two-channel local blocks in cyclic trace order
L_(a,h) and R_(a,h); the physical leg applied to an inner matrix M is
L_(a,h) diag(M,M) R_(a+1,h) when the channel count is two, and
L_(a,h) M R_(a+1,h) when it is one. The local block entries are
commuting 2×2 operator values. R_(a,h)L_(a,h)=c_(a,h) I₂ with
c_(a,h) a nonzero constant for h<32 (D1192). No commutation is used
between parameters of different vertices, or through an inner M.
For clarity, these are coefficient matrices, not forward input-map
matrices. Pullback of an inner coefficient M along X ↦ LXR is
Lᵀ M Rᵀ under entrywise dual pairing. We use entrywise operator
transpose in the local evaluation on all legs, with the cyclic
output convention (D1218 explicitly transposes the stored output).
Operator transpose is still an algebra homomorphism on each
commuting local image, so it only renames the arbitrary pair U,V.
It never reverses the order of factors from different vertices.

In each exterior Strassen leaf, the six rank-one inner terms give
local vectors l_k and covectors r_k (the transpose at the trace
output is included). D1218 verifies at each vertex:
- their six self-contractions are nonzero constants;
- their unit contraction graph is strongly connected;
- both sides span the standard inner lattice or its dual, with a
  determinant ±1 for a two-vector basis.

Fix a physical lattice Λ at a vertex that would make all 336 atoms
regular. By the content-valuation argument of D1208, within each
exterior slot h all six local vectors L_h l_k and covectors r_k R_h
are primitive at opposite scales, and their vector content is one
integer c_h independent of k. Thus t^(−c_h)L_h sends the standard
inner lattice into Λ, and t^(c_h)R_h sends Λ into the standard inner
lattice. The allowed integral inner gauges change none of these
lattice conclusions. Consequently
  t^(c_i−c_j) R_i L_j  is integral for all exterior i,j.
The operator products (R_i L_j)(R_j L_i) themselves are integral.
These identities and bounds are in the same fixed inner coordinates
for all i and j, even though their exponents c_i may differ.

D1192 is a literal linear identity of rational functions in the
commuting local alphabet. Substituting operators into its two-slot
cycle formulas therefore proves U integral and (U+I)^−1 integral,
and also both (U−2V±I)^−1 integral at the outer vertices. This is
stronger than just bounded eigenvalues or traces of these operators.

## 2. Simultaneous finite, removable, and infinite blocks

Put D=(U−2V+I)^−1 at either outer vertex. D is integral and commutes
with U,V. Fitting split its reduction into the invertible block
and nilpotent block and lift the split by Hensel factorization of its
characteristic polynomial, over the complete DVR. This is an
integral direct sum; its projectors commute with all the operators.
On the invertible block, V=(U+I−D^−1)/2 is integral.
On the nilpotent block S=V^−1 is integral and topologically
nilpotent, since
  S = 2 ((U+I)D−I)^−1 D.
The displayed inverse is integral: its reduction is minus identity
plus a nilpotent commuting operator. This covers all mixtures of
finite and infinite eigenvalues, without assuming that either V
or V^−1 is integral on the entire grain.

On the finite block the only other true denominator is
H=U+2V+I. For the D1196 two-slot invariants write C_i=A_i/(H^k_i B_i)
with k_i≥1 and polynomial A_i,B_i, so that A_i/H is integral
by multiplication by B_i H^(k_i−1). The specialized A_i at H=0
have gcd U+I by D1196. The ordinary polynomial Bézout identity in
Q[u,v]/(u+2v+1) lifts to a combination of the A_i and H that is
U+I. Multiplying by H^−1 and then (U+I)^−1 proves H^−1 integral.

It remains to split G=U−V+I on the finite block, by the same
integral Fitting argument. On its invertible part all denominators
are units. On its nilpotent part V and V+2I are units: they are
respectively (U+I)−G and G−(U−2V−I), a unit plus a commuting
nilpotent modulo t. Use D1204's normalized operator chart there;
use D1202 on the infinite block with S=1/V. The middle vertex
has the unmodified regular chart.

Here is why a scalar leading-coefficient certificate applies to
these possibly nonsemisimple operator values. Any scalar rational
expression in s,w with order e and leading denominator unit after
the stated localization becomes an integral operator expression
after removing its factor s^e. The denominator after removal is a
unit on substituting topologically nilpotent s: at s=0 its value is
a unit and the rest is commuting and nilpotent modulo t. Unit
ideals of leading minors remain unit ideals after reduction by the
nilpotent ideal, hence give one-sided channel inverses by adjugates;
the same argument applies to a linear combination of individual
block entries. D1220 verifies that the exterior bases (slots 0–3)
indeed have unit leading numerator and denominator determinant,
and that neither boundary uses a slot-dependent scaling on rank-one
outer channels (edge score zero).

We obtain an integral reference Λ₀ on which the exterior vectors
and covectors span and have a strongly connected unit graph.
Within every slot use the six inner vectors as in §1. Between
slots, any directed unit edge on any nonzero Fitting block has a
nonzero residue matrix R_i L_j; at least one inner contraction
r_k(R_i L_j)l_l has unit value because both inner sets span.
One component's connected outer graph, together with all the inner
graphs, suffices. Spanning of the reference lattice and its dual
also follows on each Fitting summand from the exterior minors and
inner frames. By the D1208 lattice lemma Λ and Λ₀ are homothetic.
Thus all subsequent product regularity tests may use the displayed
normalized block reference.

## 3. Infinite block would make an entire inner subtotal polar

For each of the 16 interior slots and each physical vertex a,
write its normalized local channels as L̂_a,R̂_a, and strip the
operator powers supplied by D1202/D1204 on the corresponding Fitting
summands. At the removable finite boundary, the powers of G are
reciprocal and cancel in the matrix
    L_a^(α) R_a^(β)
for every pair of channel labels. At infinity exactly one power V
remains, at either L or R, because the two scalar orders sum to −1.
Thus this displayed matrix equals
    L̂_a^(α) W_a R̂_a^(β),
where W_a is V on the infinite block and identity on all other
blocks. The normalized channels at ordinary/removable finite blocks
are fully split. At vertex 0 the normalized R is fully split and
the normalized L has entries that generate the unit ideal; at
vertex 2 the normalized L is fully split and R has the entry unit
ideal. The middle vertex has both sides fully split.
These properties hold across the integral direct sum by applying
certificates with the block projectors. If the infinity block is
nonzero, W_a^−1 is integral with singular residue there, so W_a
cannot be integral.

The full seven-term subtotal is independent of the inner formula.
Indeed apply the factors to the standard inner matrix multiplication
tensor sum e_ij⊗e_jk⊗e_ki. Regroup its six physical indices by
vertices. The result is a sum over three outer channel labels
α₀,α₁,α₂ with vertex matrices exactly
  L̂_a^(α_a) W_a R̂_a^(α_(a−1)).
There is no sign cancellation hidden in this formula.

For every physical leg a, either L̂_a or R̂_(a+1) is fully split.
A fixed integral one-sided inverse, followed by selecting the
desired channel on that side of the leg, extracts an arbitrary
α_a individually and turns its local factor on that side into
identity. The restrictions use different physical indices and can
all be applied together. At any vertex where the remaining factors
are both fully split, every channel choice preserves the content
valuation of W_a. At a deficient L on vertex 0, select outgoing
label α₀ so that its block entries see a nonzero leading entry of
W₀: the entry unit ideal guarantees existence. At a deficient R
on vertex 2 similarly select the incoming label α₁. These are
different labels and can be chosen independently. The other factor
at each such vertex is either identity or any block of a fully
split side, so it preserves content. The extracted tensor therefore
has valuation exactly the sum of the three content valuations of W,
which is strictly negative when any infinity block exists.
No atomwise limit of an entire seven-product slot can have a polar
subtotal. This excludes every infinite Fitting block, even with
arbitrary exact inner seven-term rebasing at these slots.

## 4. A finite ordered limit retains seven terms per slot

In the now finite reference, all normalized local channel blocks
have integral one-sided inverses. The reciprocal operator powers at
an apparent boundary may be moved into the inner formulas as
cyclic block gauges (per slot); they are invertible at the generic
point and preserve the inner tensor. For each of the seven atoms,
the integral one-sided inverses in the three physical factors
recover its inner product tensor after such gauging. Hence its
inner product tensor is regular whenever the lifted product is
regular. The sum of those seven limiting inner products must still
be the exact 2×2 multiplication tensor. Its ordinary rank is 7
over characteristic zero, so none can be zero. Their split lifts
are nonzero on the reference lattice and therefore also on every
physical lattice allowed by the exterior anchors. This holds slot
by slot, including at the removable noncentral singularities.

## Exact pins and scope

- Inner anchor frame/graph D1218:
  `509228a82197c2f40366742ef6daf571e4ecfc6373339576d239cee0af057c12`.
- Normalizer basis/zero exterior score D1220:
  `1f73b60b2e8469378d318d5a8a62d63a46bdf0af21112ca34d143e8e0d9dad98`.
- Balanced rational cycle recovery D1192, finite divisor gcd D1196,
  regular unit certificates D1191/D1206, apparent and infinite
  boundary certificates D1204/D1202 are pinned in D1208.
- Strassen's exact seven-term 2×2 rank is standard; the geometric
  rank distinction and substitution literature are not claimed as new.

There is no claim of no 335-term 8×8 algorithm. For this chart,
however, a 335-term ordered limit would need to abandon at least
one of the exterior rigidities, or use changes which do not preserve
the individual 48 block subtotals.
