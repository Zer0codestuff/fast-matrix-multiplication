# Counting the slots outside the rank-two output span

6×2×8 exact, char0, generic l=6, notation as F441. Let L,R′ index left/right physical rank-two factors. Set d=|L∩R′|, z=#slots in neither set, and E=span outputs of L∪R′, with q=48−dim E. Then **z≥2q** (stronger than the ordinary q+1 slice-rank obstruction when q>1).

Indeed project the output by E. Only the z slots survive; each has both physical coefficient matrices rank one. Regroup the tensor legs into the physical outer-left, outer-right and first inner index on one side, and the second inner index plus projected output on the other. The exact target is the product of the identity on the two-dimensional inner index with a flattening of the output quotient of rank q. Its rank is 2q. Each surviving physical A rank-one coefficient splits into a pure outer-left and first inner vector, and each B rank-one coefficient similarly splits into second inner/outer-right. Hence every surviving term is a literal rank-one matrix in this regrouped flattening. Summing proves the inequality. The analogous flattenings allow `#slots outside the right-rank-two set ≥2(48−dim E_R)`, and its symmetric version, since only the physical factor crossing the regrouped flattening needs rank one.

Together with F441's annihilator span bound, 48−dim(∩_t V_t) ≤ dim(E_L∩E_R) ≤ |L|+|R′|−(48−q) = R+d−48−(z−q). Thus

  d ≥ 96−R−dim(∩_t V_t)+z−q ≥ 96−R−dim(∩_t V_t)+q.

In particular at R=68, d≥15+q. In the extremal scenario |L|=|R′|=35, their span intersection dimension≥35 forces E_L=E_R=E of dimension35, so q=13, z≥26 and d≥28. This is a profile restriction, not a rank-68 contradiction.
