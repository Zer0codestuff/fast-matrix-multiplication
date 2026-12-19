# Interleaving the short upper/lower coordinates in the same trace gauge

The previous simultaneous A, B and C packet layout used all u lower
short coordinates in the first u tail slots. That is sufficient,
not necessary: any u physical short tail ordinals inside C's wide
band may be used. Place the upper dual basis above the other slots.
The paired alpha rays of all selected lambda directions still lie
in the wide C band whenever its upper prefix contains the same
names; this follows from the same exact alpha/beta pairing as before.
The A short flags contain the residual upper count at each deadline,
whereas C's narrower flags contain the lower count at each deadline.
B's allowed right carriers and physical role matching are unchanged.

For fixed u, the entire restricted packet price depends only on the
lower **prefix counts** at the observed A/C deadlines. Partition the
physical interval between those deadlines; enumerate the number of
lower slots in each interval, not their permutations. For each profile
run the exact A weighted deadline scheduler and the exact joint B/C
min-cost role flow. This optimizes the restricted family over all
interleavings, without claiming unrestricted rank optimality. Different
labels associated to slot ties are allowed but are not compared as an
arbitrary outside gauge. Reproducer E35_joint_interleaved_short_profiles.py.

For d8 use A widths (8,5,5,2,1,1), B extra heights (8,5,2), C wide
width 14 and extra C widths (14,12,11). The best prefix accounting is
75 (including no lower and no-A relaxed options). Interleaving the six
lower positions at short tail ordinals 6 through 11 gives 95. Raw rank
2,546, two strong packets save 136, and 12 further uncounted projection
zeros make the actual rank **2,303**, not just the guaranteed 2,315.

Nine earlier gauges were actually projected onto the *same* masks
(prefix u=0..6 and no-A u=6/7); their exact ranks are
2333,2337,2337,2344,2349,2350,2340,2342,2336. Every one independently
passes all 21,381,376 exact coefficients and three noncommuting blocks,
as does the new rank2,303. The most direct matched arithmetic prices
are 2,303+21,927 vs best prior 2,333+21,581 and identity 2,426+21,529;
the low-rank gauge is a rank/linear tradeoff, not a simultaneous strict
win against that lean prior at this particular price point. A separate
filtered-unit basis attains 2,305+21,715 or 2,327+21,582 at the same
masks; no wall-clock inference. The filtered alpha unit change is safe
below the first A deadline containing rho_L: an earlier A prefix
without rho_L remains untouched, and all later prefixes already
contain every modified earlier alpha column.

The matched structural pilot has 36 gains out of 153 local profiles
after allowing the old no-lower/no-A controls. Top full-outer incumbent
widths and one-width-transfer perturbations found no new bound in
1,508 exact Strassen/Winograd placements (116 formats, same preceding
relaxed short and prefix flow; artifact B-E35-INTERLEAVED-SHORT-OUTER-PALETTE-cap96.json).
