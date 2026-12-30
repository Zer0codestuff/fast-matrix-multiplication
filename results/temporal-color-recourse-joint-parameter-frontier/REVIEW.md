# Release review

Conservative importance: **9/10, abstract temporal graph-coloring complexity**.

This completes the joint bounded aggregate width/degree/activation
and matching-snapshot frontier for the exact offline binary Hamming
recourse problem. A supplied decomposition with bounded local event
port-count yields exact finite binary assignment tables. The new
two hard cases on a connected subcubic cactus of logarithmic diameter
and treewidth two show hardness dropping either only bounded
activation intervals or only matching snapshots, with respectively
singleton/repeated and once-only/forest individual updates. The
previous public cubic-matching and high-degree windmill results
already settle the other two individual necessities and are
credited; no duplicate novelty is claimed.

The actual proof machinery is a new exact active-interval port
compression and lifted-bag assignment on a SUPPLIED decomposition
(no decomposition finding or held numerical techniques), plus a
common bounded-degree relay/tree-bank construction. Source edge
bank flips cost B physical vertices, common same-parity relay
orientation flips cost R, and the two-phase bridge contributes
exactly R whether its two bits agree or differ. The exact optimum
is B U(H)+R(n-1) for both hard variants, and every supplied coloring
admits the stated source extraction. For once-only forests the
relay/bank trees stay continuously active and all other edges have
a single activation interval. For singleton snapshots disjoint
repeated transition blocks guarantee a zero-cost full-constraint
marker per phase when total cost is below the explicit upper bound.
Both use genuine one-edge updates. The new hardness simultaneously
bounds aggregate width AND maximum degree, unlike either earlier
result. It is unconditional NP-completeness and UGC-conditional
absence of constant-factor approximation, not an unconditional
approximation barrier.

Direct prior Adamson–Mertzios–Spirakis SIROCCO26
https://arxiv.org/abs/2511.20338v1 proves path-snapshot hardness and
an exact bounded-number-of-snapshot-components algorithm, not a
joint aggregate-width/degree/activation occurrence theorem.
The same authors' Dec15 arXiv:2612.24346v1 directly concerns
edge COVER sequences and additions to covers, a distinct objective.
Current targeted public primary arXiv/GitHub/CertXiv/Hexagon
searches did not reveal an equal result. No new general
approximation upper or decomposition technique is claimed.

Exact source README matches the preserved first sibling literally;
the original verifier failed on a missing uncut-count helper and
was not released. The separate v2 sibling fixed that helper only,
and all SHA and a separate cold default-Python replay passed with
BYTE_IDENTICAL evidence: 908,321 exact controls/census entries,
760 independent full physical optima vs lifted-bag tables, 36,914
literal table cells, 1,758 arbitrary full-marker checks, 45,302
unique individual insertions/deletions and 140,900 literal
reactivated singleton edge events. Source manifest
35034ab839cad7b4dbdcbc26d0646e80bc99c3dd73f957f9af2bbebd9caaffe9.
No measured GPU/LLM, practical optimization or hardware claim.
