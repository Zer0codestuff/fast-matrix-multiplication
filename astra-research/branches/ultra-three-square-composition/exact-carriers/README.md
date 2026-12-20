# Sharp exact shared-leg carriers at widths three and four

This concerns **ordinary exact split bilinear matrix-product wrappers**, not unrestricted matrix multiplication rank or the matrix multiplication exponent. The source matched sum has one shared first leg and independent second/output sectors. A source copy is one use of that entire sum. The scalar necessity fixture is the same as in [the heterogeneous Laurent separator](../jet-separator/README.md). For arbitrary coefficient-uniform encoders the specialization to one active scalar sector recovers this fixture, even if the encoders nominally mix sectors. We do not assert these lower bounds for coefficient-dependent maps that mix arbitrary fixed sectors.

Let M be the number of sectors, n_h their positive widths, and L the number of source copies. Write r=L−M. For c≥1 let R(c) be the smallest integer r such that binom(r,2)≥c; set R(0)=0.

**Results.** Over every field of characteristic two, and for native integral wrappers:

- For arbitrary widths in {1,2,3}, the exact minimum is
  `M + max(R(#width-3 sectors), indicator(some width at least 2))`.
- For uniform width four it is exactly `M+R(M)+1`.
- In uniform width n, for n a positive multiple of 2^(M−1), the exact minimum is `(2−2^(1−M))n` over F₂ and for native integral wrappers.
- The upper maps for all three statements use only 0,+1,−1 and work over any associative unital ring, in the order of the original bilinear product. Characteristic two in the lower does not imply the same rational optimum. A rational separator breaking the same count cannot have all its maps integral at 2.
- Uniform width three already has an unbounded strict additive exact-vs-Laurent gap: `M+R(M)` versus `M+2`.

## 1. The rank-one characteristic-polynomial obstruction

The scalar fixture in one sector has the exact pencil

    ∑_(i=1)^L ell_i(x) T_i = x_h I_n,       rank(T_i) ≤ 1.

Source first forms ell_i are common across sectors. Put their coefficients in E of size L×M (one row per source copy). The existence of all the pencils makes E injective. Let H=ker(Eᵀ), with basis h_1,...,h_r. Products between length-L vectors below are coordinatewise.

In characteristic p, suppose sector h has width n_h≥p+1; first restrict it to a (p+1)-dimensional corner. Set τ_i=tr(T_i), B_i=T_i−τ_i I. Since p+1=1 in the base field, every length-L entry-vector of B belongs to H. For any rank-at-most-one matrix T, its characteristic polynomial is `t^p(t−tr T)`; adding −τI shows

    det(tI−B_i) = t(t+τ_i)^p,      σ_p(B_i)=(-τ_i)^p.

Here σ_p is the sum of principal p-minors. Thus τ^[p] (coordinatewise Frobenius) lies in the span of degree-p products of the h_j. Apply the transpose of E^[p], with its entries Frobenius powered too. It sends τ^[p] to e_h and every pure product h_j^p to zero. Consequently

    # {h : n_h≥p+1} ≤ binom(r+p−1,p)−r.

There is no use of perfection or algebraic closure: transpose and Frobenius commute with matrix products, including over a nonperfect characteristic-p field. At p=2 this is `# {h : n_h≥3} ≤ binom(r,2)`. Unlike recovery-set arguments, it places no disjointness or sparsity restriction on the two-sided sector-specific encoders. When some width exceeds one, r=0 is impossible over any field: Eᵀ invertible would force every T_i to be a scalar multiple of the target identity, disallowed by rank one unless all are zero.

Reducing an integral identity modulo 2 gives the lower over Z and over the localization Z_(2), with no assumption that its first forms remain nonzero individually; E must still have full rank from the target identities. Zero gates can also be retained as formal slots.

The same mechanism handles a broader rank-cap fixture. If each source slice in a sector has rank at most b, choose a power P of p with P>b and restrict the target to width P+b. Take d_i to be the top-left entry of T_i, so Eᵀd=e_h, and define B_i=T_i−d_i I. All its entry-vectors lie in H. By the rank bound det(tI−B_i) equals (t+d_i)^P times a monic degree-b polynomial: the nullity of T_i is at least P. Since (t+d_i)^P=t^P+d_i^P and P>b, the coefficient of t^b is d_i^P. The same Frobenius argument gives binom(r+P−1,P)−r as an upper bound on the number of such sectors, even with arbitrary different slot ranks at most b. This applies to rank-capped slice wrappers, not to an arbitrary tensor-rank sum.

## 2. Optimal constructions with signed subset sums

Use M pure forms x_h and r auxiliary forms `ell_j = ∑_{h:j in S_h} x_h`. Give every width-three sector a distinct two-subset S_h of {1,...,r}; give each width-two sector any singleton, and each width-one sector the empty set. Channel 0 uses its pure copy. For each j in S_h another channel uses the difference

    ell_j − ∑_{g≠h, j in S_g} x_g = x_h.

For a fixed sector the supporting copy sets of these channels are disjoint: two distinct two-subsets have at most one common element. Channels from different sectors may use the same source copy because its other legs were already separated. These disjoint per-sector supports verify a true one-copy-per-carrier bilinear identity over every ring, not only scalar recoverability.

For uniform width four, give every sector a distinct two-subset and use the same first three channels. Add one extra form `ell_* = (sum of auxiliary forms) − (sum of pure forms)`. In sector h the signed mass of the three support sets already used is −x_h+x_h+x_h=x_h (pure slots have weight −1, auxiliary slots +1). The fourth channel is the extra form minus the signed sum of the **unused** old slots, giving x_h exactly. This also supplies an upper for any subset of width-four sectors among widths 1/2/3/4: assign each width-four sector a distinct pair, and use this extra channel only there.

For the optimal width-four lower, discard any one source copy. Within each sector project the output to a 3-space by a surjection P killing the discarded term's left vector; choose an injection Q with P Q=I_3. All retained terms remain of rank at most one under P(·)Q, and the target becomes x_h I_3. The lower in §1 applies to the L−1 retained slots. In general, dropping d common copies decreases every width by at most d by killing the respective d left vectors and taking a section. In particular uniform n≥3 requires `L≥M+R(M)+n−3`.

## 3. Large widths: sharp infinite family with no field division

Over F₂ the first code C=im(E) is binary linear of dimension M. For every nonzero x some x_h=1, and rank of that sector's slice is n. Since each nonzero coordinate of E x contributes at most one, C has minimum distance at least n. Griesmer's classical bound is

    L ≥ ∑_(j=0)^(M−1) ceil(n/2^j).

For recall, puncture the support of a minimum-weight word of weight d; the residual code has dimension one less and distance at least ceil(d/2), because for any word outside the span of that word, the two representatives differ on those d positions and at least one uses at most floor(d/2) of them. Iteration proves the displayed bound. The same necessity applies to integral identities via reduction.

For the upper, take all 2^M−1 forms `ell_S=∑_{h∈S} x_h` for nonempty S. In sector h use x_h directly and pair every nonempty S not containing h with S∪{h}; take the difference ell_(S∪{h})−ell_S=x_h. This gives exactly 2^(M−1) independent channels. Repeat the dictionary for multiples of that width. The upper equals Griesmer for these widths, so the exact-to-Laurent ratio tends to 2 along suitable growing M and widths. The older lower 2−o(1) from the Laurent README did not give such a matching exact upper or native optimum.

## Prior and scope

The published width-three result for **disjoint scalar recovery sets** is the Rao–Vardy redundancy bound [*Lower Bound on the Redundancy of PIR Codes*](https://arxiv.org/abs/1605.01869). The pair-subset upper here is their familiar type of construction, not newly attributed. G. Mergen's [December 19 preprint abstract](https://www.gokhanmergen.com/agentic-information-theory/papers/batch-codes-multiset-redundancy.html) also announces Frobenius-quotient bounds for disjoint multiset decoders in prime characteristic. The main extra argument here is that the **unrestricted rank-one two-sided pencil** forces a Frobenius obstruction via its characteristic polynomial, even when no disjoint recovery sets are supplied. The result is a formula and obstruction for the shared-first separation module in the [Lü](https://arxiv.org/abs/2610.18914) / [Pass](https://arxiv.org/abs/2610.28627) style, not a new scalar rank for ordinary square multiplication. No claim concerns any cryptographic protocol.

All finite witnesses and falsification tests are independently reconstructible from the formulas here. See [geometry](GEOMETRY.md) for a fixed-carrier invariant that distinguishes carriers even with the same binary linear code and minimum distance.

Final replay: `set -o pipefail; shasum -c SHA256SUMS && python3 -B replay.py | cmp - replay.json`. It checks 6,888,902 coefficient identities, 4,692 ordered block outputs in six rings, 5,460 principal-minor characteristic identities, and 14 fixed-carrier geometry cases.

[ONE-WIDE.md](ONE-WIDE.md) gives another sharp heterogeneous frontier: for exactly one width four and all other widths in {1,2,3}, the exact optimum is M+min{r : binom(r,2)≥t+2}, where t counts all widths at least three. The new lower uses the geometry of a one-equation quadratic evaluation kernel; the optimum is attained by replacing one pair in the parity dictionary by a triple and avoiding its internal edges.

[TWO-WIDE.md](TWO-WIDE.md) strengthens this when at least two widths reach four: the quadratic surplus is at least three. More generally, if the parity-column quadratic evaluation kernel of size s is a complete intersection, at most 2^s−s−1 independent target sectors can have width at least four. A native exhaustive census at (4,4,3,3) independently agrees with the resulting exact count 9.

[WIDE-BLOCK.md](WIDE-BLOCK.md) makes the quadratic lower sharp with exactly two or three width-four sectors, and gives a general signed block upper for arbitrary mixed widths in {1,2,3,4}.
