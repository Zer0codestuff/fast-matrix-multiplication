# Exact binary rank through four native helpers; five-helper frontier

This continues the A808 packet
`I=[30,39,128,140,142,161,167,169,182,186,235,239,250,252]`
in the literal A675 rank-313 algorithm modulo 2. A787/A789 proved that
I has rank 14, without fixing any of its three factors. All extensions
below freeze only the external complement of the named packet. They
are not lower bounds on unrestricted rank of the full multiplication
tensor, and they make no characteristic-zero claim.

## Four helpers: complete

A790 enumerated every inclusion-minimal unpeelable set up to width 5
(each helper in a dependency circuit on two distinct quotient modes).
A799 grew all such sets to width 4 and explicitly rechecked which
supersets are unpeelable. Among four-helper sets there are exactly
80 unpeelables. The remaining sets peel at least one helper and are
closed by the rank-17 or smaller cases of A808. Of the 80:
- 56 have a batch-substitution certificate A799.
- A802/A805 close 17 further sets in their union.
- Of the remaining seven, A812 excludes [55,113,162,172] by all 2,094,081
  dyads in its 11 by 10 paired rectangle (2,081,758 nonzero grades,
  711,629 final flag spans, max gain 5 vs 6 required).
- A817 excludes [17,236,242,248], [124,127,133,138],
  [133,134,135,138], [242,244,245,248] by joint sector conditions.
  A816 independently gives the same rank-18 lower bound by re-running
  a complete low-rank atlas on a *linear projection* of each tensor.
- A819 excludes [163,170,175,188] with the same mandatory
  V–W contact for all compatible quotient kernels: tested 1330
  augmented paired flags, max internal gain 3 / required 4.
- For [170,172,178,187] the U-sacrifice kernel is uniquely
  `span(2,4,8)` on its four ordered helpers. The B0 images are
  a single fixed nonzero image on helper 170 and zero on the
  other three. This forces the unique U–V contact of A819 c1.
  Every one of its 256 shifted tensors has rank >13 by complete
  dimension-two atlas tests. A816 c3 independently excludes this
  packet by an unrestricted projected atlas.

Thus all binom(299,4)=326,380,626 four-helper choices have exact local
rank 18. The packet already has 18 native terms, so the lower bound is
tight. A812 and A816 grade searches only require a compact paired
matrix space after factor retractions/projections; a lower bound for
a projection also bounds the unprojected tensor. An upper witness on
a projection would not imply an upper bound before projection.

## Shared quotient-kernel argument (A817)

Sacrifice h-1 terms in mode B, whose helper quotient rank is h-1.
Independence of the other paired dyads was verified for *all* native
A675 slots. A putative rank <=14+h-1 therefore gives a tensor T'
of rank at most 14 after changing the B section. Let K be the
kernel of the actual B0 helper-image map F2^h -> B0. If z is
the unique helper relation in the B quotient, then z is in K
exactly when the fixed old image b_z is zero. Enumerate all binary
subspaces in F2^h and enforce that constraint.

For a split retraction on A,C that kills the helpers and fixes I,
the projected result is T_I and every 14-term decomposition of
T' projects to a minimal rank-14 decomposition. Its paired B0-C0
columns must be independent (or one term could be dropped by
reassigning A), as must its paired A0-B0 columns. If an outside-A
functional gives zero after C projection, each of its factored
A coefficients must then be zero, hence the *full* slice before C
projection must already be zero. Mirror in C.

This tests the same K for every sector and permitted retraction:
the row span of the B helper-image matrix is exactly K^perp.
Thus the physical C column space of an outside-A slice is generated
by the XORs of C helper factors selected by elements of K^perp
intersected with the outside functional's selector. If this nonzero
space can be put in the kernel of C while killing C's assigned
helper factors and preserving C0, the putative minimal lift is
impossible. The exact test is whether the combined span is
disjoint from C0. This permits existential choices of the
retraction without enumerating B shifts.

## Kernel-conditioned fixed contact (A818)

For outside-C functional m, let u_j be the XOR of A helper factors
on selector m intersected with j, for j in a basis of K^perp.
Pick j0 with j0·z=1, and force the A retraction to send
u_j+(j·z)u_j0 to zero, in addition to the helpers assigned to A.
This is possible when their combined span misses A0. The value a
of the projection of u_j0 is then fixed, or freely chosen if its
class stays outside the prescribed-kernel-plus-A0 space. In either
case the wing equals the physical dyad a⊗b_z, because evaluation
on any B functional corresponds to j in K^perp. That dyad is
therefore required in the A–B span of a rank-14 decomposition of
I. A819 uses one contact shared by every surviving K for its first
case; no intermediate or partial run is used in the width-4 claim.

## Width five: 48 unclosed scopes as of A824

A820 enumerates 4,519,694 extensions of minimal closure roots,
obtaining 409 unpeelable five-helper sets. This is a complete
unpeelability screen, but not a complete rank census:
207 are closed by batch substitution, 43 by zero-sector, 71 by
the shared-kernel sector test (321 total in A821).
A822 closes 34 further full-kernel scopes using a rank-one
outside-corner condition. A824 extends the condition to enlarged
paired supports dictated by the active helper images of K, closing
six more. A823's collective retractions remove additional K
profiles but no separate entire helper set.

Corner condition: when a compatible K permits retraction of
T' onto I, rank 14 of T' forces all its A,C factors into their
intrinsic modal spans (by paired-column independence). They lie
in the old modal spaces plus the helper factors with nonzero B0
images. When reintroducing h-1 independent B-outside factors, the
paired scalar slices outside this allowed A×C corner must admit
rank-one completions. A complete basis of h-1 outside B dual
directions must pass the test. The omitted inside corner is freely
variable for this necessary condition, so it only excludes.
A822 also attempts constructive reinstatement on known seeds
where possible; no rank-312 output was found there.

A825 (separate logs) has two further promising unique rank-one
B-image cases. Keep them out of scope totals until those logs
and any exceptional shift are complete.
