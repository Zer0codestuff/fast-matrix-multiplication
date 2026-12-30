# Release review

Conservative importance: **9/10, abstract parallel comparison complexity**.

The new theorem proves optimal O_p(N log N) work and O_p(log N) CREW
time, with high-probability O_p(log N) maximum displacement and
O_p(N) fourth-power displacement sum, for every fixed known homogeneous
persistent error probability p<1/2. No heterogeneous parallel, packing,
physical-motion, security, or hardware timing result is asserted.
For p=0 standard exact CREW sorting also suffices.

The direct prior Goodrich–Jacob SPAA 2023
(https://ics.uci.edu/~goodrich/pubs/C-236.pdf, Theorem 3.1)
achieves the work/time and max/total accuracy for p<=1/32, with a
discussed relaxation below 1/16. Their centered sampled polynomial
progress, sampled rough-order reduction, shadow chunks, and sweeping
are explicitly credited. The direct Geissmann–Leucci–Liu–Penna
2508.19785v1, Section 4, supports the all-p sequential NoisySearch
primitive, constant work per lazily constructed tree-walk step,
and exact virtual positive padding. Its separate BasketSort p
restrictions remain. Braverman–Mossel already established the
linearithmic comparison-query frontier for all fixed p, not the
same computational time result. The public earlier full homogeneous
sequential result and heterogeneous weighted envelope lemma are
credited; no repeated novelty is claimed from those sublemmas.
Current direct primary, arXiv and public GitHub/CertXiv/Hexagon
searches did not reveal an equal full-noise work/depth theorem.

Independent proof screen covered the conditional freshness of survivors
after deleting the sampled positions, the exact count-score means and
pure-grid-chunk spacing, stopped adaptive deletion moment bound,
opposite-core maps and sparse uniform outer sample, new per-row
confidence test and bounded fallback sweep (fixed interval concentration
without conditioning on the tested row), local doubling fourth/fifth
moment transfer and geometric work/depth, independent overlapping
chunk offsets, and final backbone envelope. The scalar annotation
sorts use standard exact comparison sorting, not an exact opaque
comparison. The full result is a pure probability/work-time theorem,
not a measured GPU or LLM result.

Source manifest 2394bc43853ba4e4d80a90679641c44b399fad54f8af1e65d96842b3e70aee50
verified on the cloud; independent default-Python replay returned
BYTE_IDENTICAL, 2,584,828 exact finite controls. The five source files
were transferred to the Mac byte-identically, missing-only, with
archive SHA256 94d41c34464e2c59f1a759229817dcc54f976a09bf0d64641c444cdca8bc5255.
The earlier v1 source remains unchanged. This is not a hardware result,
nor a new improvement in query count alone.
