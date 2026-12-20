# A924: exact rational additivity through four native helpers

For the specific 14-term active packet I (A849) of the native A675
scheme, each subpacket I+H with |H|≤4 and H native, disjoint from I,
has ordinary rank 14+|H| over Q. This *does not* imply rank ≥313 for
the full tensor, or exclude a change with other helpers.

## Finite coverage already verified

A857 covers sizes 0–3. The safe binary modal-rank prefilter A856
and rational exact pass A858 cover all C(299,4)=326,380,626
four-helper choices; 631,749 need rational testing, and this
leaves 69 exact Q non-peelable choices. A859 handles 38 by batch
substitution and 27 by exact rank/kernel sectors. The remaining
four are exactly the packets checked here:

  [55,113,162,172], [163,170,175,188],
  [170,172,178,187], [170,175,301,307].

## Contact extraction (same lemma as A854, applicable at width four)

Suppose an 18-term packet had rank at most 17. In one mode b the
four helper factors have three-dimensional quotient span modulo
the core. Sacrifice three terms along that quotient, as in A857;
the residual rank is at most 14 after projection retaining the core.
The unique quotient relation z has a nonzero core sum b0,
independent of the choice of sacrifice projection.

In the other two modes a,c use explicit retractions p_a,p_c
fixing their core spaces, and a functional ell on c that is zero
on its core. Choose a set K of helpers killed by p_c; p_a kills
supplementary helpers outside K. For relation support J⊂K,
p_a takes the helper to g_j*a0 and ell takes it to z_j/g_j,
while ell vanishes on K outside J. Thus retraction in mode a
and the augmented map (p_c,ell) in mode c give exactly

  core + (a0⊗b0)⊗e_extra.

This tensor has rank ≤14 under the hypothesis, so A854's contact
criterion would give a rank ≤13 shift of the core along the
fixed paired dyad (a0,b0).

A922 finds an unconditional impossibility certificate for each of
the last three packets, using A854's universal rank-one-shift
obstruction. In the first packet there are two usable contacts.
Each can fail that obstruction only at its explicitly marked
exceptional shift. After compaction, both exceptional shifts are
*the same tensor* as the independently closed A855 shift: mode
factor scalar ratios +1,−1,−1, product +1. Thus either contact
closes this packet as well.

A923 independently reconstructs the actual three-dimensional
quotient relations, the two retractions and ell, without reusing
A854's retraction predicate, then checks the equalities above
entrywise. It also checks the exceptional shift factor scaling in
all three modes. The existing A855 certificate uses five
substitutions and the impossibility of a particular last column in
a rank-one contraction; its verified rank lower bound is 14.

All four native width-four exceptions are therefore excluded.
Next: use sparse rational quotient circuits to avoid brute-force
width-five enumeration, or deliberately change packet families.
