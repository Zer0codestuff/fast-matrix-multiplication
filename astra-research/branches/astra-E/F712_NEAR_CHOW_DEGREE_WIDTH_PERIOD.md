# F712. A near-Chow-degree necessary period for square short dimensions

Private delta of F708/F710, not a standalone advance without them. Characteristic zero theorem (and for each individual prime obstruction, characteristics other than that prime as in F709). No publication.

Let k≥2, p=k−1, q=2p+1, δ=binom(2p,p). If Rbar(<k,k,t>) equals q t, every prime ell satisfying
```
 ell²>2p,  ell|δ,  and ell ∤ k
```
divides t. Hence t is a multiple of P*_k, the product of those primes, with
```
 P*_k ≥ δ exp(−O(sqrt(k))) = 4^k exp(−O(sqrt(k))).
```
The corresponding divisibility constraints, not just the comparison with the first interval, hold at arbitrarily wide t. This sharpened period is a necessary arithmetic condition, not a standalone lower of q t + 1 for every width below it on top of existing substitution bounds and not an increase of the slope q itself.

Proof of the prime assertion. Write p=h ell+p0, 0≤p0<ell. Since 2p<ell², doubling p in base ell has at most one carry (necessarily from the lowest digit, and cannot also carry into the ell² digit). Thus Kummer's binomial valuation criterion, or Lucas applied to binom(2p,p), says ell|δ iff p0≥(ell+1)/2. Excluding ell|k gives p0≤ell−2. The prime is odd (for ell=2 the conditions cannot all hold). Choose
  d=2p0+1−ell,   L=q−d=(2h+1)ell.
Then 2≤d≤ell−3, and p,s=p>d since p0>d. The residue hypotheses in F708 hold both sides, since the low digit p0 is greater than d. Since 2h<ell, Lucas yields
  binom(L−1,p) = binom(2h,h) binom(ell−1,p0) (mod ell),
a nonzero value. Invoke F710's low-codimension lift to use F708's obstruction with ell>d, rather than the old exponentially large prime cutoff. This forces ell|t, as claimed. This includes, but is not limited to, all primes in (k,2k−1): e.g. k11 also forces 13, in addition to the prior interval primes 17 and19.

Proof of product size. For each ell>sqrt(2p), v_ell(δ)≤1 by the same carry count (or no contribution from squares in the factorial formula). The omitted primes of that size have product bounded by k because they divide k. For ell≤sqrt(2p), the factorial valuation satisfies v_ell(δ)≤floor(log_ell(2p)), so their total logarithmic contribution is at most pi(sqrt(2p)) log(2p)=O(sqrt p) by the elementary Chebyshev bound pi(x)=O(x/log x). Stirling gives δ=4^p/sqrt(pi p) times a factor tending to one. Thus log P*_k= k log 4 − O(sqrt k), sufficient for the claimed asymptotic magnitude.

Examples after also combining the second-Chern condition from F706:
- k=11: period 8,398 (=2·13·17·19), not just 646.
- k=16: period 430,882 (=2·17·19·23·29).
- k=32: period 4,155,610,296,921,974 from the large primes of δ and the F706 requirement 122. Other prime powers from F708 may further raise the necessary period; the displayed periods are not claimed maximal.

The operational finite-palette consequence from F711 sharpens to at least 4^k exp(−O(sqrt k)) critical states (at least 2k−O(sqrt k) phase bits), under exactly F711's architecture restrictions. For rational-ramp folding, apply each obstruction in a common good folding characteristic that is not any prime in P*_k, as F709.
