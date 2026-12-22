# F680. No minimum local state-tensor basis shortcut for Fibonacci incidence

This is a scoped falsification, not a bound for unrestricted asymptotic rank. Treat the two state transitions as a fourth factor in the defining one-bit recursion. Let P=[[1,0],[1,0]], N=[[0,1],[0,0]]. The local tensor is
 M = a0 b0 c0 ⊗ P
   + (a0 b1 c1 + a1 b2 c1 + a2 b2 c2) ⊗ N.
Contracting the 2-state matrix factors along a word, from initial F to any terminal state, realizes the original Fibonacci incidence language. Natural rank-four decomposition produces exactly (1+sqrt13)/2 per bit by counting nonzero words. The following negates a tempting rank-preserving improvement by rechoosing its exact four-factor generator basis.

**Claim:** every minimum ordinary rank decomposition of this exact one-step 4-tensor has its state-factor rays P,N,N,N, regardless of the expressible alternative B/C bases in the three N terms. It suffices to handle any field.

Group A and state as one mode versus B⊗C. Matrix flattening rank is four (four distinct B,C pairs). Its A,state image is
 U=span(a0⊗P,a0⊗N,a1⊗N,a2⊗N).
Thus in any four-term formula the four A,state dyads form a basis of U; no state factor escapes span{P,N}. Write any such dyad with nonzero P coordinate; its A ray must be a0 (project state to P mod N). There are at most two such basis dyads because they live in a0⊗span(P,N).

If two dyads have nonzero P component, the other two dyads project onto an independent A/A0 basis in the N slice. Extracting these via duals shows their B⊗C factors have B ray b2, as the reduced target is (a1 c1 + a2 c2)⊗b2⊗N. Mod out b2 and the two remaining terms would give a rank-two decomposition of the diagonal two-term tensor P b0 c0+N b1 c1. Its rank-one factors are rigid (two independent factor rays on each of its three legs; or read rank-one elements in its two-dimensional matrix pencil). One of its two state factors must be N, contradiction.

There is exactly one P-component atom. The P slice forces its physical factors to be precisely a0,b0,c0 up to compensating scales, so rescale its state factor to P+λN. The residual three N terms would express
  a0 b1 c1 + a1 b2 c1 + a2 b2 c2 − λ a0 b0 c0
with rank ≤3. If λ≠0 this is the four-term UT2 tensor up to basis permutations/scales; border rank at least 4 because its slice span contains an invertible matrix and the normalized operators do not commute. An explicit normalization via the invertible sum of the a0,a2 slices leaves a1 a nonzero matrix unit spanning distinct eigenspaces of the normalized diagonal a2 slice. Thus λ=0.

The remaining N slice has A-flattening rank3, so its physical simple terms are nonproportional and none can equal the P-side product (its contraction slices have B in span(b1,b2), never b0). Consequently even their tensor-power words have no literal ray duplicates, and the original nonzero-word count for this chosen evaluation method is unchanged (scaling a state factor by nonzero scalar cannot change which words vanish). This does not forbid mixing one-step ranks >4, block-size changes, border degenerations or general shared/canceling evaluation. Our F675 weighted physical box method already surpasses the counted-word baseline, so a proof of this claim alone would not meet a discovery announcement bar.
