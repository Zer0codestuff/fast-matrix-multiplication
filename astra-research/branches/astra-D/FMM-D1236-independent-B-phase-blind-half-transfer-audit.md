# D1236 — B's phase-blind sparse half transfer, §§1/3 audit

Pin 66d9f1fc90c64e9a779ae301f865305eacb04b568155ef6900f4ba2df9947e52.
**Pass, conditional on §2's two marginal physical entrances**, in
particular the augmented receiver. No new gate replay.

* The nominal half size m=w/2 is eventually divisible by K=CH
  because both are powers of two and H²/w→0 while K=O(H^(3/2)).
  Marked slots are distinct and Θ(H) apart in each complete
  period. There are b=mq/K transfers. The leaf product sets of
  the two trees are disjoint, and w rounded products, w−1
  additions follow exactly: (m−b−1)+(m−1)+b+1=2m−1.
  At an old dyadic node size j count at most min(b,m/j)
  changed ancestors; splitting at j≈m/b≈H gives O(b log H).
  Moved fraction is q/(2K)~2/(9H) and maximum depth is
  log₂w+1. No random leaf decision or duplicated raw input.
* In local units g=Δ/2, each successful half reports an even
  displacement from the same N_H in its ordinary binade.
  Their real sum lands exactly on the global grid because
  the displacement sum is even. For u=a+1/2, the sum of
  floor(u/2) and floor((u+1)/2) equals floor(u), including
  negative u. Thus the literal last addition is exact on
  simultaneous success and equals the exact-root target
  away from half-integer a. On other inputs the one-ulp
  rounding envelope from the physical §2 range and its
  L² convergence yield the asserted limiting terminal
  error. Neither an unshifted odd-phase assumption nor
  independence of half success events is required.
* Height d with exactly 2^d distinct binary-tree leaves
  forces every leaf at depth d, so under iid products it
  has the same joint law with the exact sum as the failed
  balanced comparator at a=−3/4. The extra height is minimal
  in this fixed one-use binary-tree model. The necessary
  limiting ρ≥1/2 is correctly limited to two balanced
  halves: for ρ<1/2 choose a in (1/2,1−ρ), where
  both even selections are zero but the exact target is
  one. Since local shift is μ_H H times the global moved
  fraction, ρ≥1/2 is the first-order 2/(9H) threshold
  in that architecture only.
