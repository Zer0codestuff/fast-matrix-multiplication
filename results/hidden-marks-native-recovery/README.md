# Rectangular trace recovery without supplied marks
 
The native-query threshold for [known far marks](../rectangular-native-recovery/README.md) still applies when the marked labels are hidden. The promise remains that two marks exist, that they are far apart in the clean order, and that the same adversarial error has marginal rank strictly below half the raw dimension at each.
 
Generate native candidate formulas by trying label pairs. To compare two candidates, find coordinate probes that span the coefficient row space of their explicit clean difference. The observed panels then validate the restricted cross-clamp equalities without trying to validate an arbitrary error tensor globally. A deterministic tournament needs only linearly many comparisons in the size of the shortlist. This follows the same native field-size threshold, and the non-unique actual mark labels need not be recovered.
 
[Proof](UNKNOWN-MARKS-NATIVE-THRESHOLD.md). The white-box comparison of ordinary read-once matrix products is credited to its primary source in the proof. The new part is the error validation from pairwise clean differences and the rigidity implication on the measured cross panels.
 
Exact Python 3 replay, standard library only:
 
    shasum -a 256 -c VERIFIED-SHA256.txt
    python3 -B unknown_marks_native_replay.py | cmp - unknown-marks-native-replay.log
 
This is a proof fixture, not a full decoder implementation or runtime benchmark. It includes completely different cyclic orders, alternating rectangular widths with identical raw dimensions, overlapping claimed pairs, and residuals invisible on the observed panels. This is a recovery theorem for ordinary matrix products, not a scalar multiplication count.
