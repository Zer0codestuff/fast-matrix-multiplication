# Optimal exact power-of-two normalization by a width-sized cycle graph

Local B constructive complement to polynomial-spread obstruction (d45f11f7…) and sparse exponent support recovery (d54d91cb…). This exact normalization does not change any dot or mask, accepts arbitrary signs, and gives a **uniform worst-case O(E) Word RAM correctly rounded product when the optimally gauged span is O(log Q)** given the existing O(E) integral tape. Raw exponent span can still be polynomially large. Cost is in compact words, not only p-bit floating instructions or global rank.

## 1. Complete diagonal gauge class on connected supports

Write p-bit stored data Xᵢℓ=mᵢℓ2^aᵢℓ, Yℓⱼ=nℓⱼ2^bⱼℓ. Zeros impose no span requirement. Let each row, each column and each lane have independent integer gauges r_i, c_j, h_ℓ. Define scaled exponents
```
          aᵢℓ−r_i−h_ℓ,          bⱼℓ−c_j+h_ℓ .
```
A selected scaled dot is exactly 2^(−r_i−c_j) times the original selected dot even if signed inputs cancel. This is simply cancellation of the same lane exponent on both sides; no extra per-product nonlinear operations and one output power-of-two rescale.

On a connected bipartite mask, the gauge class is **all** exact coordinate-wise dyadic scalings with a single correcting scalar per selected output, when preservation is required on the full bilinear tensor (equivalently all lanes remain formally available). Indeed if arbitrary A and B scale exponents uᵢℓ and vⱼℓ obey uᵢℓ+vⱼℓ=gᵢⱼ for each edge and each lane, subtract the same identity for ℓ₀. Then uᵢℓ−uᵢℓ₀=−(vⱼℓ−vⱼℓ₀) along every edge, and connectivity forces a global value for that lane difference. Thus signs of r_i,c_j,h_ℓ may be chosen so the scale is as above. The affine mask is connected for every field: any two rows with different slopes share one point, and rows with equal slope connect through a row of another slope; each point has a row neighbor. If one tailors scalings only on the active monomials of a particular instance with structural zeros, cross-lane compatibility graphs may split; the complete-class claim does not exclude smaller instance-specific scales there. The proposed scaling still works in all cases.

## 2. Optimal normalized width D by w vertices and all directed cycles

Fix h. The best row translation is r_i=max_ℓ(aᵢℓ−h_ℓ) over its nonzero lanes, and the best column translation is c_j=max_ℓ(bⱼℓ+h_ℓ). They put largest stored exponent at 0. Having every translated exponent in [−D,0] is equivalent to all pairwise differences within each row or column having upper bound D. Rewriting gives the lane graph inequalities
```
     h_k−h_ℓ ≤ D + C_{ℓk},
     C_{ℓk} = min( min_i(aᵢk−aᵢℓ), min_j(bⱼℓ−bⱼk) ),
```
with a minimum over only pairs of nonzero entries and absent directed edges omitted. The minima can be scanned in O((#rows+#cols)w²) words. For a common candidate D, the system is feasible iff this graph with shifted arc costs D+C has no negative-weight directed cycle: necessity is telescoping, sufficiency is shortest distances from a source with zero edges to all lanes. Integer costs yield integer gauges. Thus the exact optimum integer spread is
```
       D₀ = max(0, ceil(−min_cycle mean C)).
```
If no cycle, take D₀=0. One can use the classical [Karp minimum-cycle-mean algorithm](https://doi.org/10.1016/0012-365X(78)90011-0), or use simple binary search over [0,2U] when original absolute exponent≤U, with Bellman–Ford O(w³) worst-case on this dense lane graph per iteration. A witness shortest-distance pass recovers one optimal h, after which compute the row and column maxima. Scale exponents remain polynomially bounded: shortest paths can be taken simple and each original weight is at most 2U in magnitude; hence |h|=O(wU), |r|+|c|=O(wU). Each exponent fits logarithmically many bits if U,w polynomial. This proof optimizes the **exponent span** of the chosen integer mantissa representation; one may extract trailing zero bits from each individual mantissa before choosing all a,b, an exact representation change independent of the graph.

All cycles really matter. Put w≥3 lanes on a directed cycle and use w A rows. In row i make the clockwise differences a_{i,k+1}−a_{i,k} equal to H except at edge i, where the difference is −H(w−1); the cycle sums to zero, so these rows exist. B rows can have all exponents zero. An arc of clockwise length d∈[1,w−1] has C=H(d−w). In a closed walk of length m the sum of clockwise lengths is at least w and a multiple of w, so a simple cycle of length m<w has mean ≥H(w/m−w), strictly above the w-cycle's −H(w−1). Taking H=w−1 leaves at least integer gap 1: even rounding (ceiling) the allowable D after checking **all shorter simple cycles** can miss the threshold. In particular comparisons based only on pairs/2-cycles need not find the optimum. This counterexample is for normalization, not an APSP reduction.

## 3. Exact deterministic thin arithmetic after solving the gauge

After alignment write X′=2^(−D₀)A_int and Y′=2^(−D₀)B_int with |A_int|,|B_int|<2^(p+D₀). Run the provided exact all-ring selected tape over integers modulo 2^v, for v≥2(p+D₀)+ceil(log₂(2w))+2, to get all selected integer dots. Their true absolute values are <2^(v−1), so balanced representatives are exact. Correctly round each physical output from integer ·2^(r_i+c_j−2D₀), using leading bits, guard and sticky, ties-even. This is deterministic and independent of signs, cancellations, and proximity to midpoints. If D₀=O(log Q) and p=O(log Q), each operation uses O(1) RAM words; the tape and the final rounding have O(E) work. Up to quasilinear multiword factors, large D₀ costs Õ(E(1+D₀/log Q)), not necessarily helpful vs sparse-support or direct sparse-limb exact accumulation.

On the one-shot affine mask, the new normalization contributes O(Q²w²+w³log(2U)), which is o(E) on the previously audited strict thin range w≤Q^(1/285000), since E=Q³ and log(2U)=O(log Q). Charge any existing fixed mask tape setup separately. Thus it suffices to be diagonal-equivalent to a narrow-window input; unknown row/column and lane scales are recovered optimally before the one integer tape. The pointwise monomial preservation also means one could run the sparse-support compiler instead; since row/column scaling shifts all exponents at a given output by a common amount and lane gauges cancel, **s_e is invariant** under these diagonal scalings. These are complementary parameters. Prior distinctions: difference constraints/minimum cycle mean are classical, and the aligned exact integer tape modulo a word-sized power of two is already a standard comparison (see Uznański's fixed-point word-model appendix, cited in b3ff46b7…). This note supplies an exact efficiently decidable affine-family criterion and a completeness argument for the tensor-preserving diagonal scaling class, not novelty for either primitive or a global dense speed record.

## 4. Stronger optimum: actual significant bit intervals and distinct leg widths

Strip trailing powers of two from each nonzero signed mantissa. Let `aᵢℓ+ηᵢℓ` be the exponent of its highest nonzero magnitude bit, where η=bitlen(|m|)−1; similarly use `bⱼℓ+θⱼℓ` on B. Optimize a first-leg coordinate bit width `L_A=A+1` and second-leg width `L_B=B+1` independently, with A,B≥0. The best common-grid shifts for each row and column now put their **lowest bit** at 0:
`r_i=min(aᵢℓ−h_ℓ)`, `c_j=min(bⱼℓ+h_ℓ)`.
Upper-minus-lower bit endpoint constraints (including self-pairs) give two parallel labeled lane arcs
```
  ℓ→k type A, weight αℓk = min_i(aᵢk−aᵢℓ−ηᵢℓ), shifted by A;
  ℓ→k type B, weight βℓk = min_j(bⱼℓ−bⱼk−θⱼk), shifted by B.
```
These are exactly the conditions for the two rescaled integer input matrices to have respective absolute magnitude bound 2^L_A and 2^L_B, even when original input mantissa lengths differ. The relevant target for the modulus is `W=A+B`, not max(A,B). It can be minimized **exactly** with O(w⁵+w² log U′) additional word operations (up to minor log terms and the same O(Q²w²) scans), where U′ is any known polynomial bound for W (e.g. 4U+2p). Here is an explicit algorithm:

1. For each start lane, use shortest-walk dynamic programming, indexed by length t≤w, number r of A arcs, and current lane, to compute the smallest weight of each exact type signature r A and s=t−r B for a closed walk to that start. Minimize over starts, obtaining constants C_{r,s}. This uses O(w starts × w² time/count pairs × w² arcs)=O(w⁵) operations. Empty signatures are omitted. Because any negative cycle contains a negative **simple** cycle and it has length≤w, all constraints rA+sB+C_{r,s}≥0 exactly characterize feasibility (including loops).
2. At fixed trial W substitute B=W−A. Every constraint becomes an integer affine lower or upper bound on A, or rejects if its coefficient r−s is zero. Intersect the interval 0≤A≤W and apply correct ceil/floor to the rational endpoints. Binary search W and choose an integral split, then obtain h by one shortest-distance pass.
3. Scale both inputs to those exact signed integers (no further grid shift); run one modular tape with modulus bit count `v≥L_A+L_B+ceil(log₂(2w))+2`. Output exponent r_i+c_j is added after exact balanced integer decode. This optimizes the **sum** of uniform leg bit-widths over the complete diagonal gauge class in §1, so it is stronger than using twice the optimum common exponent spread plus twice p. At pinned w this preprocessing is still o(E).

For a strict factor-two gap between common and separate widths, take two lanes with two A rows of single-bit exponents (0,H) and (H,0), and B exponents all zero. The first leg must have spread at least H+|h₁−h₂|; the second has |h₁−h₂|. Two equal shifts attain A=H,B=0. Symmetric width uses A=B=H in the optimum, paying twice the exponent contribution. The full arithmetic baseline still charges the exact signed modulus work, not physical hardware timing.
