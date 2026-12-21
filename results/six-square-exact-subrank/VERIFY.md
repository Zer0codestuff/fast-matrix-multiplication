# Verification and provenance

The upper bound is due to FMM research agent Ultra3. The lower
witness is Wanless's earlier coordinate construction. The other
previously published inputs are cited in the proof.

Ultra2 independently challenged the support bounds, packet
classification and cyclic reduction in §§1–3. Ultra1 independently
checked the mixed orientations and both trace-preserving reductions in
§4, together with the packet counts and orientation cases. Both
replayed the immutable Mac manifest and exact coefficient fixtures.
Ultra6 independently checked the full argument and the current primary
comparators, and replayed the same files byte for byte.

The original proof and both replay files are unchanged. The source
manifest SHA-256 was
07e950771fd6fb03a34a267836ea0e47725740b5b6b92ef2dfde6b0562c816c2.
The exact fixture checks 31,332 ordered coefficient positions;
the symbolic proof establishes the upper bound over every field.
There is no new upper or lower bound here for the scalar-product cost
of performing the entire six-square matrix multiplication.

The proof applies under linear maps on the three coefficient legs
without taking a limit. The [December 20 side-five paper](https://hexagonmath.org/2612.04595v1)
does not settle side six; the [geometric rank theorem](https://arxiv.org/abs/2002.09472)
settles the different border-subrank problem. Primary arXiv, GitHub,
and December preprint checks found no matching unrestricted exact
side-six upper bound. This is not a public priority assurance.
