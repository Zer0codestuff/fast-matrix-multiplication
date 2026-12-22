# F279 — Connected CRT packets restore the denominator slope almost to twice dimension

For the folded path tensor of F270, fix odd p and k≥1 with d=(p^k−1)/2. At power h write N=d^h, s=s_h for the number of CRT fields, and r_opt=2N−s. For a rational or Q_p tape of r nonzero terms, let B be its maximum intrinsic p-denominator depth in the original integral probe basis.

**A. General seed.** For every fixed 0<δ≤1, uniformly over r≤r_opt+(1−δ)s,
```
liminf_(h→∞) B/h ≥ k−k/d.
```
This restores the whole average-profile slope, rather than the factor of one half from F278, almost up to one extra slot per CRT field. The average-profile slope can be lower than the optimal-rank slope k−1/e_k. The two coincide for k=1.

**B. Cubic p=7,k=1.** Put N=3^h, s=3^(h−1), and Δ=2N−r>0. Necessarily 1≤Δ≤s. Let q=floor(s/Δ) and L(q)=max{a+2b : a,b≥0 integral, 2^a 3^b≤q}. Then
```
B ≥ ceil([2(h−1)−L(q)]/3) ≥ ceil((2/3) log_3 Δ).
```
Thus every cubic tape, even if r≥2N, satisfies r≥2N−floor(3^(3B/2)). For r≤2N−3^(γ h) at any fixed γ>0 in the nonempty range, B/h≥2γ/3. For r≤(2−ε)N at any fixed ε>0 in the nonempty range, the entire *optimal* slope 2/3 is forced. The finite estimate recovers the optimal depth ceil(2(h−1)/3) whenever Δ>s/2. Strictly below twice dimension is essential to this proof; no pole bound for r≥2N or full matrix multiplication claim.

## 1. Connected packets in a split algebra

Let K be a field and A a separable algebra that becomes a product of N scalar fields over a finite Galois extension F/K. We use A commutative and unital. Over F write T as the sum of its N native coordinate-product tensors D_i, whose factors in each leg form bases, and also as the sum of r tape tensors t_j defined over K. In the labelled multiset (D_i,−t_j) split the linear matroid into connected components. Their linear spans are a direct sum. The entire signed sum is zero, so it is zero in *each* component. Repeated and opposite tensors retain distinct labels; all tensors in the multiset are nonzero and a singleton component is impossible.

For a component containing g native tensors and m actual tape terms, its span rank is at most g+m−1 by the displayed nontrivial relation. [Lovitz–Petrov, Theorem 4](https://doi.org/10.1017/fms.2023.20) says that connectivity forces its span rank to exceed the sum of the three individual factor-span dimensions minus three. If g>0, all three dimensions are at least g. Hence
```
3g ≤ d_1+d_2+d_3 ≤ g+m+1,   so m≥2g−1.
```
Call a component *efficient* if g>0 and m=2g−1. For an efficient component all three d_i equal g; in the corresponding leg its factor span is exactly the g-coordinate subspace, since its native factors already span that subspace. **Every actual term in its packet has each of its three factors supported in that very same group of coordinates.** Its sum of actual terms is the literal block diagonal product on those coordinates. Inefficient components with g>0 have m−2g≥0; those with g=0 have m≥2. Summing m−2g over all components proves that there are at least 2N−r efficient components.

The Galois action permutes native labels and fixes every actual term label, even when some actual tensors coincide. Its semilinearity preserves dependencies in both directions. Each component with a native term contains at least one actual term (the D_i alone are linearly independent), so that fixed label forces the whole component to be invariant. Thus each native coordinate group is a union of entire Galois orbits, i.e. of local CRT fields. In particular there are at most s efficient components. This gives another derivation of the exact 2N−s lower bound, and of literal separation at equality. It also recovers the F272 good single-field count: if r=2N−s+t, at least s−t efficient groups must fit in s fields, so at least s−2t of the groups have just one field. No assertion that all groups (or all terms outside the efficient ones) have pure factors.

Small-group refinement: in a tape of length 2N−s+t, the number of fields **not** contained in an efficient group of at most q fields is ≤(q+1)t/q for every integer q≥1. Indeed, if E is the number of efficient groups, s−E≤t is the sum of (group field count−1) over efficient groups plus the total field count in non-efficient groups. Each efficient group of more than q fields has size at most (q+1)/q times the amount it spends. In particular a finite order statistic of derivative profiles can be used, with a bounded loss depending on q below.

## 2. One efficient packet enforces a coefficient pole

Use the identification with L=Z_p[u]/f_d tensor-powered h, proved in F270; it is unimodular in the integral probe basis (on each leg). Split over the top local cyclotomic E_k and write L'=L⊗O_{E_k}. The original coordinates map to evaluations at all distinct root tuples. For a tuple α define
```
D(α)=Σ_axis v_p f'_d(α_axis).
```
An output lattice vector in L' supported solely on α must have coordinate valuation at least D(α): its unique tensor Lagrange polynomial has top monomial coefficient equal to that coordinate divided by ∏ f'_d(α_axis). The uniformizer convention is v_p(p)=1.

Choose α in an efficient packet S. Normalize the first two factors of every actual term to be primitive on L, absorbing all their scalar valuations into the output factor c. Then for a term of depth at most B we have p^B c∈L. Evaluate the packet identity at the two original integral units. Its α-coordinate is 1 by the exact *packet* identity, not just by the whole tape. Thus some actual term of this packet at those inputs has value at α of valuation ≤0. Since the scalar inputs to the two primitive forms are integral, the corresponding output factor c satisfies v_p(c_α)≤0. This same c is supported in S. Find a polynomial multiplier w in L' which kills S except α and is nonzero at α. Applying the single-coordinate lattice condition to p^B w c proves
```
B ≥ ceil(D(α)−v_p(w(α))).
```
There is no need to evaluate either original input at a non-integral CRT idempotent. There is also no component different in the single split coordinate: all estimates are in L' in the original basis after extending integrally. The multiplier is only used in the proof, not required as an additional tape operation.

For a packet with at most Q split coordinates, choose for each other coordinate one differing axis and one factor u_axis−α_other. Their product costs at most 2(Q−1)/(p−1) in valuation: the difference of distinct folded roots (inverse pairs of p-power roots of unity) factors into two nonzero root-of-unity differences with valuations each ≤1/(p−1), as in F278. Thus choose any α in this packet and use loss O_p(Q).

## 3. Count packets and derive A

Write e_i=(p−1)p^(i−1)/2 and e_max=e_k. There are exactly e_i roots at level i and each contributes k−1/e_i to the derivative valuation (F270). The uniform tuple mean of D(α)/h is k−k/d (the sum of the e_i is d, and there are k levels). For any fixed η>0, all but o(N) coordinates have D(α)≥(k−k/d−η)h by the law of large numbers. Their complement is a union of Galois orbits, but the next pigeonhole argument only needs its coordinate count.

Under the stated slack condition, Δ=2N−r≥δs≥δN/e_max; at least Δ efficient groups exist. Groups are disjoint, so at most N/Q groups have more than Q split coordinates. Fix Q>2e_max/δ, and select any efficient group of size ≤Q which is not disqualified by entirely atypical roots: at most o(N) groups can even touch an atypical coordinate. Such a group exists uniformly for all tapes once h is large. Apply §2 to a typical α there; the loss is bounded independently of h. Divide by h, then send η to zero. At d=1 the bound is 0 and also follows directly. This proves A.

## 4. Cubic logarithmic bound even for a sublinear deficit

In the cubic at p=7 all split roots contribute 2/3, and each two distinct roots differ at valuation exactly 1/3. The latter follows since the cyclic cubic is totally ramified, so conjugates of the integer generator have equal reductions and their differences are divisible by the uniformizer. The derivative val 2/3 is the sum of two positive valuations, each a multiple of 1/3. The Galois group acts regularly on the three roots, and hence freely on every tuple when h≥1.

By §1, some efficient packet has at most q=floor(s/Δ) full size-three orbits. First fix one root value on the first axis, killing the other two by an integral polynomial of cost 2/3 at survivors. This leaves exactly one split coordinate per field in the packet, a set of size ≤q. If more than one survivor remains, pick any remaining axis that is not constant on it. If this gives b∈{2,3} nonempty values, choose a smallest nonempty fiber of size at most 1/b of the input set. Multiply by a factor for each other root value appearing among those survivors on that axis. This costs (b−1)/3 at all later survivors and cannot resurrect an already killed point. Continue until one α remains. If a binary and b ternary selections were made, their split ratios obey 2^a 3^b≤q. Thus the loss is ≤[2+L(q)]/3. The inequality L(q)≤2 log_3 q follows by comparing binary cost 1 with 2 log_3 2 and ternary cost 2 with 2 log_3 3. Now D(α)=2h/3 and q≤s/Δ, giving both claimed bounds.

The rank bound and the depth statement are over Q_p (or rational tapes embedded there), not positive-characteristic tapes. Greedy selection favors one target, not a simultaneous isolator for arbitrary prescribed α. For mixed profiles that distinction matters; §3 uses a simpler isolator to preserve its chosen high-profile tuple.

## Verification and novelty scope

The splitting theorem and the signed-multiset connected-components proof technique are Lovitz–Petrov; no priority is claimed for them, ordinary separable multiplication rank, or the possibility of connected length-2g−1 interpolation over a split g-component algebra. Here their equality condition is used to get a quantitative rank-versus-depth obstruction for non-separated tapes in a **fixed** integral probe lattice. Toy exact checks and exhaustive/sampled greedy replay: `python3 f279-replay/check_packets.py`. These replays are not used in the proof and there is no publication.
