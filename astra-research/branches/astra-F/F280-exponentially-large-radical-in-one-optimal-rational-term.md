# F280 — Exponentially large square-free denominator in a single optimal rational term

Fix k≥2, p=3, and the explicit folded 0/1 matrix-product probe of F270, d=(3^k−1)/2. Put e=3^(k−1). At any power h≥1 use the literal integer probe bases and let N=d^h, r_opt=2N−s where s is the number of rational CRT fields. For a rational rank-one tensor term t, let den(t) be the lcm of its coefficient denominators in those bases. Let rad denote the square-free radical of a positive integer; all logs are natural.

**Theorem.** Uniformly for every h≥1, the minimum, over exact **rank-optimal** rational bilinear tapes, of the maximum over their individual terms of log rad den(t) satisfies
```
(e−1)/(2e−1) · Θ_inert(e) ≤ min_tape max_term log rad den(t)
                          ≤ log 3 + θ(2e−3),
Θ_inert(e) = Σ_{q prime, q<e, q≡2,4,5,7 (mod 9)} log q.
```
In particular it lies between (1/3−o(1))e and (2+o(1))e as k→∞, with both constants uniform in h. Some **single literal tensor term**, not merely the union of denominators across the tape, has at least (1/3−o(1))e/log e distinct denominator primes. This is a lower on rational coefficient denominators *after* taking the radical, distinct from the p-adic exponent growth in F270/F279. It does not concern full square MM, arithmetic circuits with divisions, or best unrestricted rank over an arbitrary set of coefficient primes.

**Near-optimal aggregate extension.** At length r_opt+t, at least
```
G = max(0, [(d^h−((3^(k−1)−1)/2)^h)/e] − 2t)
```
disjoint actual packets, each of 2e−1 terms, individually satisfy that same lower bound and the same distinct-prime count. Moreover the total sum, over all actual tape terms, of log rad den(t) is at least G(e−1)Θ_inert(e). This stronger constant is the singleton regime.

**Wider slack.** Fix 0<δ≤1 and take h large enough that 3^(1−h)≤δ/4. Even throughout r≤2N−δs, there are at least δs/2 disjoint actual packets, each containing at most C=ceil(4/δ) top fields and no other fields, with per-packet max log rad den(t) at least
```
(e−1)/(2Ce−1) · Θ_inert(e/2) = (1/(6C)−o(1)) e.
```
The total of log rad den(t) is at least (δs/2)(e−1)Θ_inert(e/2). The bound is uniform over these h as k grows; this wider slack does not require the packets to be singletons.

## 1. Inert-prime pole occupancy lemma

Let O be the integer ring of an unramified local field extension of Q_q of degree e, q a prime and e>q. Its multiplication tensor lives in the two O-dual lattices and one O output lattice over Z_q. Take any exact tape of 2e−1 nonzero terms. At least e−1 of the individual rank-one tensors themselves must be nonintegral in these lattices at q.

Proof. Call b terms bad and subtract *all the good terms* from the integral target tensor. The residual S is integral, although its expression as a sum of the b bad tensors need not be termwise integral. Its first flattening has rank ≤b over Q_q, and hence modulo q too (all (b+1)-minors vanish integrally). Its first-input kernel modulo q is a space V of dimension a≥e−b in the residue field E=F_(q^e). Reducing **only** the good terms gives a valid tape for true multiplication on V×E, with at most (2e−1−b) terms. In particular its first forms restricted to V span the entire dual: any common nonzero kernel x would have multiplication by x identically zero, contradicting invertibility.

If a≥2, pick a−2 independent first forms from this restricted tape and pass to their common zero space W, of dimension two in V. This removes at least a−2 distinct terms. On every one of the q+1 lines of W, multiplication by a nonzero vector has rank e as a map on E. Each remaining term's first form on W, if nonzero, is nonzero on exactly q of these lines; a zero form contributes none. Each active term has slice rank at most one. Double counting thus requires at least e+ceil(e/q) remaining terms. Consequently
```
2e−1−b ≥ (a−2)+e+ceil(e/q) ≥ (e−b−2)+e+ceil(e/q),
```
impossible because ceil(e/q)≥2. Thus a≤1 and b≥e−1. No residue is taken of a bad term by itself, and the good-term reductions may vanish without impairing the lower bound. The identical argument gives b≥e−1 for a local tape of length L whenever L<2e−2+ceil(e/q).

**Product upgrade.** Let the unramified algebra be a product of c fields of degree e, total g=ce; take a tape of length 2g−1 and e>2q. It again has b≥e−1 bad slots. Otherwise the same integral residual gives V of codimension at most b≤e−2, so every component projection of V has dimension ≥e−b≥2. Choose a basis of V* from first forms of the clean reduced tape on V; the true slices are injective in x, so these first forms span. Its dual basis in V projects to a spanning list in every field. For each field pick two dual basis vectors with independent projections there. Take their union, spanning a space W of dimension L≤2c; this is precisely the common kernel in V of the other a−L selected tape forms, so that many actual slots are removed. A uniform x∈W has nonzero projection in each particular field with probability ≥1−1/q². Multiplication slice rank is e times the number of nonzero projections, so expected true rank ≥g(1−1/q²); no joint independence of the component projections is needed. Each remaining term is active with probability at most 1−1/q. Therefore
```
2g−1−b ≥ a−L + g(1+1/q) ≥ g−b−2c+g(1+1/q),
```
contradicting e>2q. This uses all dimensions as F_q-dimensions; W need not be a field module.

## 2. Why all these primes are genuinely inert in every maximal-level field

At p=3 the maximal rational CRT field is E_k=Q(ζ_(3^k)+ζ_(3^k)^−1) of degree e. For q not 3, all 3^k-th roots of unity remain distinct modulo q and arithmetic Frobenius raises them to the q-th power. Thus the residue degree of the primitive real root is the least j≥1 with q^j≡±1 modulo 3^k. For q≡2,4,5,7 mod 9 we have v_3(q²−1)=1. The elementary binomial induction v_3(x³−1)=v_3(x−1)+1 for x≡1 mod3 gives the order of q² modulo 3^k exactly 3^(k−1). Since the real quotient by ±1 has this same odd size, the order of q there is e. For q≡1,8 mod9 the order is ≤e/3 when k≥2. So the indicated four of the six invertible residue classes are precisely the inert classes here.

The original tensor order L=Z[u]/f_d tensor-powered h, identified unimodularly by F270 with the 0/1 probe, splits *integrally* into its local CRT product over Z_q at every q≠3. Indeed over a finite **unramified** splitting ring all the roots of f_d have distinct residues: equality of ζ+ζ^−1 values implies equal or inverse roots by the quadratic with these roots. Hence the Vandermonde and coordinate CRT are integral isomorphisms there, and Galois descent identifies the orbits with the finite étale factors over Z_q (equivalently, use simple-root Hensel factorization, and tensor powers of finite étale algebras). Rational component idempotents, sums of orbit idempotents invariant over Q, belong to L⊗Z_q, and the local factors have their unramified integer rings. For a singleton rational packet of type E_k at an inert q, its projection therefore has the local lattice O above. In particular, if its projected actual tensor has a pole at q, so does the original actual tensor: all these projections have integral matrices on the respective lattices. Unimodularity also preserves the lcm of denominators in the physical integer probe coordinates.

## 3. Packet counting produces a prime palette in a single slot

Apply F279 §1 over Q with the common real cyclotomic splitting field (or over Q_3, where all rational field components remain distinct local fields of the same degrees). A tape of r_opt+t has at least s−t efficient fully supported packets and therefore at least s−2t packets that contain exactly one rational CRT field. The number of top fields is exactly s_top=(d^h−((3^(k−1)−1)/2)^h)/e by F270; at most 2t can fail to be a singleton efficient packet. These packets use disjoint actual slot labels. At rank optimum all packets qualify.

For each qualifying top packet and each prime in Θ_inert(e), apply §1 to the *same* rational list of 2e−1 terms after localization and projection. At least e−1 slots in the packet are bad at that prime; count the incidences (q,slot) weighted by log q. This gives per-packet weight at least (e−1)Θ_inert(e) and at least the average in some one slot. Counting unweighted incidences likewise yields one slot with at least (e−1)/(2e−1) times the number of palette primes. In fact the chosen slot of high weighted *palette* count has at least that weight divided by log e many palette primes, so both asymptotic bounds can hold on the same slot. This does not mean all counted primes occur in the same coefficient entry; den(t) is the lcm over the entries of **one** rank-one tensor t.

For the wider slack, write s_i=(b_i^h−b_(i−1)^h)/e_i with b_i=(3^i−1)/2. Since e_i=b_i−b_(i−1), s_i is the divided difference of x^h at b_i,b_(i−1), a sum of h nonnegative monomials of degree h−1. Both b_(i−1)≤b_i/3 and b_(i−2)≤b_(i−1)/3, so s_(i−1)≤3^(1−h)s_i. Hence (s−s_k)/s≤3^(1−h) for h>1 by summing a geometric series. Of the ≥δs efficient groups, at most δs/4 can touch a non-top field, and at most s/(C+1)<δs/4 can have more than C fields. At least δs/2 disjoint groups have between one and C top fields and no other fields. For each prime q<e/2 in the same residue classes, use the product upgrade of §1 inside each localized group, since it is a product of copies of the *same* unramified degree-e field. Its r_group=2ce−1 actual slots include at least e−1 poles. The incidence argument gives the wider-slack bounds, including the displayed constant from Θ_inert(e/2)~e/3.

By the prime number theorem in arithmetic progressions for fixed modulus 9 [classical theorem, exposition by Kedlaya](https://kskedlaya.org/ant/chapter-5.html), Θ_inert(e)~(4/6)e and the palette count is ~(4/6)e/log e. No unproved distribution assertion, changing modulus, or primitive-root density conjecture is used. A finite list of primes suffices to use this result at any particular k independently of the asymptotic theorem.

## 4. Matching radical order of growth by exact rational interpolation

Use the separated optimal tape in F270: a field of degree e_i uses 2e_i−1 products at nodes 0,…,2e_i−3,∞ (or one scalar product if e_i=1). Reduction by a monic polynomial causes no new denominator primes. The finite interpolation coefficients have denominators dividing (2e_i−3)!; this statement is only a support bound for their primes here. The rational CRT in/out coefficients are integral at q≠3 by §2. Hence every actual term's square-free denominator has primes drawn from {3} union the primes up to 2e−3. The same set works for all h, since the total power is handled by CRT with component degrees bounded by e, *not* by tensor-powering a constituent interpolation tape. This is a single exact tape attaining the upper, of length r_opt. Prime number theorem gives the upper (2+o(1))e in the logarithmic radical metric. It does not say the full log denominator, counting multiplicities, is O(e) independently of power h: F270 already forces depth proportional to h at 3.

## Replay and attribution

`python3 f280-replay/check_pole_occupancy.py`: independently replays the denominator incidences of exact rational interpolation on actual unramified folded components, checks the prime inertness criterion by literal modular orders, and tests the projective shortening count. The local occupancy lemma is new here as an application of ordinary linear shortening and the residue of an integral *residual* tensor. The prior ingredients are CRT/Frobenius, the prime number theorem for fixed progressions, classic polynomial interpolation, and Lovitz–Petrov packet structure as used in F279. No comprehensive novelty, unrestricted arithmetic lower bound, or Paradigma-scale claim. No publication.
