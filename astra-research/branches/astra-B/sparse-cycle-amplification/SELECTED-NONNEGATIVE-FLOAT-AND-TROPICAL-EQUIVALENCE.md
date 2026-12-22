# Factor-two selected nonnegative binary dots and selected min-plus are equivalent

Local B complement to the all-mask APSP implication 9d00a7c0…. For **any fixed same bipartite mask**, compact exponent range and polynomial width, the nonnegative floating task with a componentwise factor-two answer is equivalent up to randomized polylog time overhead to the **integer selected min-plus product on exactly that mask**, at the same width. Forward scalar encoding is deterministic; reverse reduction uses independent lane-shared random uniform words and O(log E) exact min-plus calls. No width inflation, edge padding, dense extraction or arbitrary-precision real arithmetic in this equivalence. The reverse is for factor two, not correct rounding, and it does not apply to signed subtraction.

## 1. Models and easy direction

Number of requested coordinates E; width w polynomial in E, graph indexed explicitly or the fixed tape supplied. Nonnegative inputs are given as nonnegative p-bit integer mantissas and normalized binary exponent, with p=O(log E) and polynomially bounded exponent magnitudes stored in O(log E) bits; zero is supported. A factor-two result means S/2≤z≤2S edgewise, returning zero iff the exact dot is zero. Selected min-plus accepts integer weights of polynomial magnitude and +∞, returning the coordinatewise exact selected minima. Word work, data conversion and setup matter; no arbitrary real unit-time arithmetic is allowed.

Selected min-plus reduces to factor-two nonnegative on the same coordinates by the leading exponent of the binary powers encoding, as in 9d00a7c0… §3. Given block weights in [−M,M] or +∞, use left exponents −g(a+M+1)+2 and right −g(b+M), g=ceil(log₂ w)+4, with +∞ representing zero. If m is the desired finite min and h=−m−2M−1 then the true S is in [2^(gh+2),w·2^(gh+2)]; every admissible approximation has floor(log₂ z) in [gh+1,g(h+1)−1]. True floor division by g reads h exactly, even when negative. Exact zero reads infinity. This is a robust succinct-word version of the established integer base encoding (Alon–Galil–Margalit, [*On the Exponent of the All Pairs Shortest Path Problem*, §2](https://web.math.princeton.edu/~nalon/PDFS/agm1.pdf)); not a claim of novelty for scalar encoding.

## 2. Reverse: shared lane reciprocal-uniform max sketch, with explicit margins

Fix one selected coordinate and write c_l=Xᵢl Y_lj≥0, S=Σ c_l. In a single trial choose independent uniforms U_l on the discrete grid `{1/J,2/J,…,J/J}`, with J a power of two ≥1024w. **Reuse the same U_l across all coordinates** in this trial. Let
```
    M=max_l c_l/U_l.
```
If S>0 and t≥S then every c_l/t lies in [0,1]. For Z=#{l:c_l/U_l>t}, the success probability for each lane is c_l/t up to error 1/J, directly by counting grid points; for a zero lane the event is impossible. Independence across lanes, product complement, and a union bound give
```
    Pr(M≤t) ≤ exp(−S/t + w/J),       Pr(M>t) ≤ S/t + w/J.
```
In particular `Pr(M≤(7/5) S)<.498` and `Pr(M>(21/10) S)<.478`. These decimal margins can be certified using `5/7−1/1024>.7` and `exp(.7)≥1+.7+.7²/2+.7³/6+.7⁴/24>1/.498`; `10/21+1/1024<.478` is rational. With K an odd O(log(2+E)) number of independent trials and a sufficiently large absolute constant, standard independent Bernoulli tail bounds show that every median lies in `[(7/5)S,(21/10)S]` simultaneously with probability at least 1−E^−c for any fixed c. No independence across output coordinates is assumed; use a union bound. If S=0 all trials are exactly zero without any probability argument.

The primary close comparison is Stoev–Taqqu [*Max-stable sketches: estimation of ℓα-norms, dominance norms and point queries for non-negative signals*](https://dept.stat.lsa.umich.edu/~sstoev/max-stable-sketches_1.pdf) (α=1 gives exact Fréchet max stability in ideal precision). Do not credit the generic max-sketch trick as new. Here the simpler **word-discrete reciprocal uniform** bound suffices, and lane sharing makes every full sketch executable by one same-mask tropical product.

## 3. Exact discrete logs for the word implementation

Use q(x)=floor(64 log₂ x) for positive dyadics, q(0)=−∞, with no numerical logarithm required. If x=m2^e with positive integer m, then
```
       q(x)=64e + bitlength(m^64)−1.
```
Compute m^64 by six squarings on 64p=O(log E)-bit integers (constant number of RAM words) and take bit length. For U_l=(j+1)/2^B the same implementation uses at most B+1 mantissa bits, with B=ceil(log₂(1024w))=O(log E). To get q(7/4), set m=7,e=−2. Large actual exponents are only stored as signed integers; no binary exponent is expanded.

At a trial run one exact integer **selected max-plus** computation with left weight q(Xᵢl) and right weight q(Y_lj)−q(U_l). Negating gives the selected min-plus oracle with +∞ sentinel. The returned integer R differs after division by 64 from log₂ M by <2/64: each two input floors can lose <1/64 and subtraction of the noise floor adds <1/64, and taking a maximum preserves this uniform perturbation. Median across independent trials preserves the same error. Output zero for the infinity sentinel; otherwise return a pure power 2^e where
```
       e = floor((median(R) − q(7/4) + 32)/64).
```
On the good event, the unquantized median M/(7/4) lies in [4S/5,6S/5]. Thus its log₂ differs from log₂ S by ≤log₂(5/4)<1/3 (since (5/4)^3<2). Discretization of R and q(7/4) adds <3/64; nearest-integer rounding of e adds ≤1/2; sum is <1. Hence S/2≤2^e≤2S on every requested edge. Negative output exponents are rounded by true floor as written. For each degree/lane sample only B random bits are used. Only scalar compact exponent operations occur outside the exact oracle; no data products in floating arithmetic are relied on.

Both reductions have O((inputs+E) polylog E) auxiliary work per oracle-call count, with O(log E) calls in the reverse. If a hypothetical oracle beats literal input materialization, either provide logarithmic virtual lookup as in 9d00a7c0… §3 or use the unconditional Ω((|L|+|R|)w) worst-case probe bound on both problems: for max-plus use all−∞ on one side and all 0 on the other, and change one cell to 0; a nonisolated selected output changes from −∞ to 0. For the factor-two problem use all 0 and all 1. Thus their uniform total work already covers materialization, including for two-sided randomized correctness probability ≥2/3 by the same-query coupling. If the tropical oracle itself is randomized, amplify its all-output correctness before running the sketch and union bound over the O(log E) calls.

## 4. Consequences and limits

The selected approximation hardness in 9d00a7c0… is a **matched max-plus hardness**, not a misinterpreted precision or huge integer-complexity artifact. On dense masks alone this gives the same truly-subcubic status as integer APSP under randomized polylog reductions. On any fixed sparse mask the exact same-mask equivalence still holds, and the universal degree-bucket/rectangular quotient is what transfers a polynomial improvement to APSP; nothing here claims a masked routine follows with the *same* time bound from a hypothetical dense APSP improvement. The word-discrete, finite report is an elementary combination of prior facts; priority for the same selected-operator equivalence has not been established. This says nothing against the bounded-grid/small-support/smoothed positive algorithms or exact low bilinear product-count tape in the different arithmetic model.

## 5. Reproduction

Run `python3 verify_selected_nonnegative_float_tropical_equivalence.py`: 211 requested coordinates on three generic masks, 178 exact rational threshold-probability checks (independent discrete product law), and 152,131 marked exact max-plus coefficients for 721 shared trials on each mask. All resulting approximations satisfy the factor-two interval, including 33 exact zero outputs. The fixtures include input exponents down to −95,000, terms tied and singly dominant, ordinary integer mantissas and signs excluded as claimed. This is finite replay of the oracle interface; the simultaneous probability for asymptotic masks comes from the proof, not sampling alone.
