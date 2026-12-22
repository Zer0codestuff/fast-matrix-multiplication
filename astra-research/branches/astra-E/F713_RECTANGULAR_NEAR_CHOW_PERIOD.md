# F713. Rectangular near-Chow-degree necessary period

Private extension of F712 with exactly the same K/GRR and incidence hypotheses from F708/F710; the new step is arithmetic. It concerns full ordinary geometric border rank, not a rank algorithm or a new coefficient in width.

Let a,b≥2, p=a−1, s=b−1, n=p+s, q=n+1, δ=binom(n,p). At saturation Rbar(<a,b,t>)=qt, every prime ell>sqrt(n) for which ell|δ and ell does not divide ab must divide t (characteristic zero; each obstruction also holds in characteristic not ell under F709). Their product P* satisfies
  P* ≥ δ exp(−O(sqrt(n))),
with an absolute O constant; the possible omitted factor ab has log O(log n) and is absorbed. For aspect ratios bounded away from 0/1, log P*=n H(p/n)−O(sqrt(n)), where H(x)=−x log x−(1−x)log(1−x). In particular all but an exponentially small fraction of integer widths fail the saturation test on any fixed large balanced aspect; this is a residue statement for fixed a,b, not a new slope or a comparison to all known inequalities.

Proof: write p=h_p ell+p0, s=h_s ell+s0. Since n<ell², the valuation of δ is one precisely when the low digits carry, p0+s0≥ell; there cannot also be a carry into ell². Since ell∤ab, both p0,s0≤ell−2. Set d=p0+s0+1−ell, L=q−d=(h_p+h_s+1)ell. Then 1≤d<ell, p0,s0>d, and p,s>d. If d=1, n=L is divisible by ell while p is an ell-adic unit (p0>1), so F701 already requires ell|t. Otherwise F710 supplies the improved K-support lift for d<ell, and Lucas gives
  binom(L−1,p) = binom(h_p+h_s,h_p) binom(ell−1,p0) (mod ell),
a nonzero value. Invoke F708 for this L,d. Product size: the omitted large prime factors of δ divide ab and have exponent one; every small ell≤sqrt(n) has valuation at most floor(log_ell n), so their logarithmic product is O(sqrt(n)) by the elementary upper bound pi(x)=O(x/log x). The entropy estimate follows from Stirling. In the square case this reproduces the near-4^k phase period of F712.

There is also a minor p-adic variant of F708: if e=v_ell(L), its conclusion is ell^(max(0,e−v)) | t when v=v_ell(binom(L−1,p)) may be positive, with the other residue hypotheses unchanged. Indeed the target lower K-Chern coefficients are divisible by ell^e and the leading target coefficient has valuation v whenever v<e, by the same Vandermonde calculation; if v≥e this test is vacuous.
