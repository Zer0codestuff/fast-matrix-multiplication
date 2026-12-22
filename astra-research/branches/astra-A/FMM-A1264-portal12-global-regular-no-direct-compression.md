# A1264 — universal direct-compression obstruction on the whole finite portal12 chart

A1258 had excluded all Laurent/Puiseux infinities and the pole t54=−1 for *any* physical gauge with termwise-regular tensors, but left exceptional finite unit choices. They are now excluded for direct paired compression as well. This is confined to the twelve-selector chart; no claim that rank 152 is impossible outside it.

At every finite choice of the eleven nonzero Laurent units (not just generic choices) in characteristic zero:

* When finite t54≠±1, all three opposite-pair dictionaries have rank 153. In each physical vertex, the 153 balanced single-term cyclic product matrices and identity span M6.
* At t54=0 the same is true. At t54=+1, the bank leading-coefficient tensors, with their per-term grading normalization, give an everywhere removable termwise limit; all three pair dictionaries again have rank 153 and all three physical orders span M6.

The certificate is explicit unit minors: 153×153 in the three pair dictionaries and 36×36 in the three physical matrices, in each of the ordinary/zero/+1 slices. Every pivot lies in the units of Q[u_j^±1,t54,(1−t54²)^−1] (Laurent units only on the two slices). Generation uses exact tuple exponents with fraction-free Schur updates and unit stripping. Independent verification replays selected fixed minors by ordinary Gaussian elimination in Q(t54)[u_j^±1], with a different representation (univariate rational-function coefficients), reconstructing entries directly from the pinned tape. All 18 required minors pass; three redundant ordinary checks with t54 invertible also pass. Early packed-exponent pilot A1260 should not be used for ordinary cases; A1263–64 supersede it.

By A1258 any termwise-regular limit in arbitrary time-dependent physical GL must therefore reduce to one of these finite charts. The universal full physical order forces the Laurent physical gauge to be scalar-times-integrally invertible at each vertex by invariance of the unit lattice under all matrix units. Thus arbitrary such gauges and all finite unit exceptions still leave all pairs independent, ruling out direct one-bank linear rank reduction as well as a literal two-ray merger, even at any regular termwise boundary of this twelve-axis chart. It does not exclude inter-term pole cancellation or replacement, and it does not cover the other 48 shear directions or other schemes.

Reproduce `python3 -B fmm_a1264_independent_portal_unit_minor_verifier.py` from the branch. Certificate `FMM-A1263-exact-tuple-portal-symbolic-pivots-result.json`; verification `FMM-A1264-independent-portal-unit-minor-verify.log`. Next target: contacts beyond the twelve-axis chart, not additional finite samples inside it.
