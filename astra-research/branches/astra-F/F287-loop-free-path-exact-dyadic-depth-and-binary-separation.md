# F287 — A loop-free 0/1 path probe with exact dyadic depth in every power

Let k≥2, d=2^k−1, and let A be the ordinary **loop-free** d-vertex path adjacency. Take the d coefficient matrices P_0(A),…,P_(d−1)(A), where P_0=1, P_1=x and P_(i+1)=xP_i−P_(i−1). Their 0/1 property is the unfolded coefficient proof of F254. They define an integer 0/1 tensor T consisting of linear probes of an ordinary d×1 by 1×d product, not of all entries of the product. At power h let N=d^h. Put e_j=2^(j−2), b_j=2^(j−1)−1 for 2≤j≤k+1, and b_1=0.

**Results uniform in each power h≥1.**

* R_R(T^⊗h)=N. The exact rational and Q₂ ranks are both `2N−Σ_j(b_j^h−b_(j−1)^h)/e_j`.
* The optimum worst **dyadic** denominator exponent among exact rank-optimal rational tapes is exactly
  ```
  D_h = max(0, max_{2≤j≤k+1} ceil[ h(k+1)−j+1−(2h−1)/e_j + Λ₂(e_j,1,e_j) ]),
  ```
  where Λ₂ is the explicit finite function of F286, with degree-one value zero. That function is legitimate here at p=2, not for arbitrary wildly ramified Q₂-fields.
* In particular d=3 (k=2): the exact rational rank is (3·3^h−1)/2 and the exact dyadic depth at that rank is 2h−1. The residue-field rank R_F₂(T^⊗h) is at least (3−o(1))N as h→∞ for every fixed k. This makes its ratio to the real rank at least 3−o(1); for the d=3 seed the ratio to rational rank is at least 2−o(1).
* Also at exact rational optimum, the worst log denominator **prime to 2** of one actual term has optimum between (1−o(1))e log e and (2+o(1))e log e for e=2^(k−1) as k→∞, uniformly in h. This is separate from the exact dyadic depth.

No claim for unrestricted data circuits, full matrix multiplication or a fixed rank bound above twice the algebra dimension. This gives another field/height separation for probes, rather than a new dense exponent separation.

## 1. Integral identification and the real 2-power cyclotomic tower

The path's monic characteristic/minimal polynomial is P_d by tridiagonal expansion and the endpoint cyclic basis. The monic top-coefficient pairing (F270) and these P_i bases are unimodular, identifying the tensor with multiplication in L=Z[u]/P_d. For z+z^−1, `P_d(z+z^−1)=(z^(d+1)−z^−(d+1))/(z−z^−1)`. Thus the roots are α=ζ+ζ^−1, one per inverse pair of all nontrivial 2^(k+1)-roots excluding ±1. The level j of primitive 2^j-roots defines the Galois real field E_j and degree e_j. Their monic polynomials are iterates of C=x²−2 composed j−2 times (the degree-one factor is x), since C(ζ+ζ^−1)=ζ²+ζ^−2. For j≥3 these polynomials reduce mod 2 to x^e_j and have constant term of valuation one, hence are Eisenstein. So α is a local uniformizer, E_j remains a degree-e_j field over Q₂, and these real and local fields are nested. The field orders have integral power bases by distinct valuations of α^r mod Z.

As in F270, on h-fold ordered tuples of roots the Galois orbit with highest level j has degree e_j, hence the multiplicities in the displayed rational rank. F279 gives its exact rational/local rank and purity of every optimal tape, with the upper from ordinary component interpolation. Over the reals the algebra splits into N scalar fields; CRT gives rank N and the unit input slice gives the matching lower.

## 2. Why the excluded dyadic tie never occurs here

For j≥3, Galois elements act on `π=α=ζ+ζ^−1` by odd a modulo 2^j up to inversion. For nontrivial elements a is not ±1 modulo 2^j. The difference factors as
```
σ_aπ−π = (ζ^a−ζ)(1−ζ^(−a−1)),
v_{E_j}(σ_aπ−π) = 2^(v₂(a−1)−1) + 2^(v₂(a+1)−1) ≥ 3.
```
Here v_E=e_j v₂, and the valuation formula follows from the uniformizer of each primitive 2-power root of unity (shift its Eisenstein polynomial). One of a−1,a+1 is divisible by 2 exactly once and the other by at least 4. Thus for every nontrivial wild σ the λ_σ=v_E(σπ/π−1) of F286 is at least 2.

This is sufficient for the sole odd-residue argument in F286: when the generator valuation numerator r is divisible by p=2, the terms of (1+ε)^r−1 with power one have valuation ≥λ+e_j≥λ+2, and all powers ≥2 have valuation ≥2λ≥λ+2. The binomial terms silently tied at λ=1 in arbitrary dyadic fields, but cannot tie here. All other steps of F286 (trace duality, isotope residues, and projective congruence tree) are characteristic-zero statements valid at 2. Therefore its minimal-generator different formula and exact local denominator calculation apply with c=1,w=e_j. In fact the same extension applies to any totally ramified abelian dyadic field with λ_σ≥2 for all nonidentity automorphisms; no general claim for the other fields.

## 3. Exact lattice cutoffs and depth

At a root z=ζ of the numerator z^n−z^(−n), n=2^k, evaluating its derivative and differentiating α=z+z^−1 gives `P'_d(α)=±2n/(z−z^−1)²`. Because ζ² has order 2^(j−1), v₂(z−z^−1)=1/e_j. Thus the original reducible-order derivative price is k+1−2/e_j. Meanwhile the derivative of the degree-e_j minimal polynomial is the chain product of the j−2 factors 2 C^l(α), l=0,…,j−3, so its v₂ is j−1−1/e_j, including zero at j=2. These are distinct valuations.

The exact component output lattice cutoff in F270 §2 applies verbatim (the projections onto O_Ej are integral and surjective). It is Σ_axis v₂P'_d(α_axis)−v₂q'_j(α), maximized at fixed highest level j by making every axis level j. This gives h(k+1)−j+1−(2h−1)/e_j. Combine with the dyadic version of F286 §4; rational upper representatives preserve the exact tape and local denominator by the same coefficient-local-continuity argument. For k=2 the two Λ's are 0 (the e=2 local optimum is integral); the cutoff max is max(h,ceil(2h−3/2))=2h−1.

## 4. Binary rank and prime-to-2 height checks

Modulo 2, the one-axis polynomial P_d reduces to x^d since all its root-level factors do. Thus the h-fold binary algebra is F₂[u_1,…,u_h]/(u_i^d). Bläser's radical-dimension bound in the form of F267 gives
```
R_F₂≥3N−2N·Pr[S_h<m]−N·Pr[S_h≥2m−1],
```
where S_h sums h independent uniforms on {0,…,d−1}. Choose m=ceil(h·(d−1)/3), strictly between half the mean and the mean up to rounding. By concentration both normalized tails tend to zero when fixed d≥3, proving the separation. This does not claim matching integer-rank upper.

For an odd prime q the original order is finite étale over Z_q: distinct inverse pairs of 2-power roots reduce to distinct α values. On the top E_(k+1), the residue degree is the least a with q^a≡±1 mod 2^(k+1), by Frobenius on the roots. Exactly q≡3,5 mod 8 are inert at every level j≥3, since modulo sign these are 5 mod 8 and hence generators of the cyclic real quotient (by elementary 2-adic binomial lifting). Apply F282's per-prime collision count to one top pure packet. For palette q<e each contribution averaged over the same 2e−1 actual slots is ≥`((2e−1)/(q+1)−1)log q`. The PNT in the two fixed classes mod 8 gives Σ log q/(q+1)~(1/2)log e and Σ log q=O(e); one term has the asserted log denominator prime to 2. The separated CRT interpolation tape with integer finite nodes and ∞ yields the upper via (2e−3)! exactly as F282; CRT adds no odd prime factors. These two prime-height bounds need not be attained by a tape simultaneously minimizing its dyadic depth.

## Replay

`f287-replay/check_loop_free.py` reproduces the literal 0/1 path matrices, factorization, dyadic different and minimum generator indices, exact local minimizers, and both folded and cutoff formulas for small k,h. The replay is not a finite proof of the analytic rank lower bound or of the prime number theorem. No publication.
