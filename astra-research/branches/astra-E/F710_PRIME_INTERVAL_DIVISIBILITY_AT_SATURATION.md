# F710. A prime interval divides any saturated rectangular width

Private candidate consolidating F701, F706 and F708 with a sharper geometric lifting bound. No announcement/publication. Main new assertion here is over characteristic zero (the same proof excludes each prime ell separately in all characteristics different from ell, as in F709). It concerns full, unmasked ordinary geometric border rank.

**Theorem.** Let a,b≥2, q=a+b−1. If Rbar(<a,b,t>)=qt, then
```
 P(a,b) = product of primes ell satisfying max(a,b)<ell<a+b−1
          divides t.
```
This is in addition to the F701 divisibility (a+b−2)/gcd(a−1,b−1)|t and the stronger second-Chern conditions where applicable. When some listed prime does not divide t, the lower bound is qt+1. In the case a=b=k, log P(k,k)=(1+o(1))k by the prime number theorem. Thus it imposes a period at least exp((1+o(1))k) for even considering saturation. It does **not** make the leading coefficient higher or establish that a multiple of the necessary period achieves equality. At small/balanced widths other existing techniques can give stronger bounds; the residue restriction is also valid at arbitrarily large t.

The proof below supplies the one ingredient not in F708: a degree≤c lifting bound rather than ≤2^(c−1). This removes the old ell>2^(d−1) hypothesis at precisely the higher codimensions needed for the prime interval. It also improves the prime-power variants of F708 by the same replacement.

## 1. Independent points in low-codimension Chow fibers

Let p=a−1, s=b−1, n=p+s=q−1. Use X=P^p×P^s⊂P(A) for the rank-one Segre, G for the Grassmannian of q-quotients, D for the Chow divisor, and f:Y→D for the incidence of a rank-one point in the kernel. For any integral Z⊂D of codimension c in G with c≤min(a,b), the geometric points of the fiber over the generic point of Z are at most c distinct rank-one points and are linearly independent.

First, a kernel containing r independent rank-one points lies in an incidence image of codimension at least r: the choice of points takes at most r·dim X=r(q−1) dimensions and containing their r-dimensional vector span has codimension rq in G (or is impossible if r exceeds kernel dimension). Applying this for r=c+1 shows the generic fiber cannot contain c+1 independent points.

Now exclude dependence among ≤c independent points and an extra distinct point. Choose a minimal supporting subset of r independent rank-one points, r≥2, so the extra rank-one matrix has expression Σ_(i=1)^r λ_i x_i y_i^T with every λ_i nonzero. Put α=dim span{x_i}, β=dim span{y_i}, d_x=r−α,d_y=r−β. Sylvester's rank inequality, applied to X·diag(λ)·Y^T, gives α+β−r≤1, i.e. d_x+d_y≥r−1. The dimension loss among unconstrained ordered r tuples of Segre points is at least
  (r−α)(a−α)+(r−β)(b−β)
  = d_x(a−r)+d_y(b−r)+d_x²+d_y².
This follows by first selecting the two spanning spaces in their Grassmannians and then the ordered projective points inside them. With m=min(a,b) and r≤c≤m, this loss is at least
  (r−1)(m−r)+(r−1)²/2.
Once the r points are chosen, imposing containment of their r-dimensional span costs rq in G. The net codimension of kernels admitting this configuration is therefore at least
  r+(r−1)(m−r)+(r−1)^2/2 = 1+m(r−1)−(r−1)^2/2 ≥ m+1,
where the last inequality uses integer codimension and the minimum over 1≤r−1≤m−1 (at r−1=1). We did not add parameters for the extra point or its coefficients: their existence only imposes the necessary rank deficiency on the already selected ordered tuple. This locus cannot contain the generic point of any Z of codim c≤m. If the intersection were positive-dimensional, choose a maximal independent subset of distinct points of rank≤c and then another distinct point, which would violate this same constraint. This proves the claimed finite independence, without requiring the fiber to be scheme-theoretically reduced.

A closed point of the reduced generic fiber over the characteristic-zero function field has degree ≤c (degree equals size of its geometric Galois orbit). Its closure is a multisection of degree ≤c. In characteristic different from ell one can first take the reduction over the perfect closure as in F709, then descend the point over a finite purely inseparable intermediate extension. The resulting total degree is a product of an integer ≤c and a power of the ground characteristic, and is still a unit at ell as long as ell>c.

## 2. Transfer to higher K-congruences

For the F708 construction, use any d with p,s>d and ell>d. The degree bound in §1 applies to every support codim c≤d. Every needed multisection has ell-unit degree, so the same localized K_0 lifting through codimension d, and hence the indecomposable CH^d/GRR constraint from F708, work verbatim without the former Bézout size restriction. No change to the factorized Koszul map, Quot extension, or residue computation is needed.

Now choose a prime ell with max(a,b)<ell<q and put d=q−ell. Then p,s>d, ell>d, and p,s<ell (indeed a,b<ell); thus all residues and unit conditions of F708 hold with L=q−d=ell, e=1. In F708 §2 the indecomposable c_d coefficient of a pushed class is a linear combination of binom(ell,p−i), 0≤i≤d−1, all divisible by ell. In §3 the supported class required by a saturated degeneration has this coefficient congruent to ±d·t mod ell, since lower K-Chern coefficients vanish and the coefficient at d is a unit. Therefore ell|t, proving the prime interval result.

## 3. Comparators / intent

For individual formats or a statement of novelty, compare other lower bounds separately. In particular for t<δ=binom(a+b−2,a−1) the ordinary one-step border-substitution bound F703 already gives qt+1, so that regime does not establish a new numerical value. The arithmetic restriction matters also on widths much larger than δ; e.g. F709 exhibits <8,8,3458>, where the earlier two congruences and simple substitution fail but the higher prime 11 excludes saturation. Neither a drop in ω nor an upper bound is claimed. Preserve private local storage.
