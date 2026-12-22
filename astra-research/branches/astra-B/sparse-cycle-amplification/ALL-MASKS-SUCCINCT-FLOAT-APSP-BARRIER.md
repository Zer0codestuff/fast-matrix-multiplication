# Universal conditional exponent barrier for succinct-exponent selected floating products

This strictly extends d45f11f7… beyond the affine mask. It applies to **every simple bipartite mask**, not just regular/connected or geometrically factorable masks, in a uniform model. The auxiliary quotient is only an input-cloning reduction, not a physical dense-call algorithm. No claim concerns arithmetic rank, bounded-spread fixed-point inputs, or hardware multiplication counts.

## 1. Statement

Let `G_E=(L,R,edges)` be any uniformly accessible sequence of finite simple bipartite masks with E distinct outputs; remove isolated input vertices. At width w, a black-box compiler receives stored arrays on L×[w] and R×[w] and returns one value for each edge's true dot. Assume it returns a componentwise factor-two approximation (at exact zero it must return zero), just for inputs that are nonnegative powers of 2 or zero, ≤1, with p=Θ(log E) significand bits and polynomial signed exponent magnitudes stored in O(log E) bits. Correct rounding with ideal normalized finite exponents is included. The black box is a usual word-RAM algorithm with compact ordinary input layout or coherent indexed input access, with all work charged.

For a fixed α>0 let w=Θ(E^α). Suppose on all such inputs there is a uniform E^{1−δ}w·polylog E total time algorithm for some fixed δ>0. Assume the graph sequence is accessible at a useful density of sizes: for every sufficiently large logical dense side n, find and build a member in n^{c}≤E≤n^{1/max(1,α′)} for a fixed c>0 and α′>α, with setup ≤O(E polylog E), and width as above (any ordinary geometric family gives this with suitable c). Then polynomially bounded integer-weight APSP on n vertices has randomized time
```
          O(n³ E^(−min(α,δ)) polylog n)
             = O(n^(3−c min(α,δ)) polylog n).
```
Thus even a power saving below E w in **uniform worst-case** compact-word time is impossible under the randomized APSP conjecture. If an algorithm's time guarantee is expected uniformly for every input, the same expected-time implication holds with deterministic correctness (Las Vegas) or amplification for two-sided error as usual. No implication for expected time under a particular bounded-uniform/smoothed input distribution. If sizes are not sufficiently dense and accessible, the consequence is only for the corresponding logical sizes/costs, not the full APSP hypothesis.

## 2. Universal near-E rectangular coverage with verified cloning maps

Use original degrees in all of L and R, placing vertices into floor(log₂ degree) buckets. The ≤(1+floor(log₂ E))² ordered pairs of buckets partition edges. Choose one bucket pair with at least m≥E/(1+floor(log₂ E))² edges; call its edge-induced bipartite graph H, omitting unused vertices. Let Δ_L,Δ_R now be actual (in H) max degrees. The original L bucket, with degree range [D_L,2D_L), has at most E/D_L vertices, and the R bucket at most E/D_R. **Simplicity** gives m≤E²/(D_L D_R), and Δ_LΔ_R<4D_L D_R≤4E²/m. No regularity is being inferred.

There are positive integers a,b with
```
   a≤m/Δ_L,  b≤m/Δ_R,  P:=ab≤m,
   P≥min(m/2, m³/(16E²)) ≥ E/polylog E.
```
Start with floors of the two ratios, each at least 1 and ≥half its ratio. If the product exceeds m, keep a and replace b with floor(m/a), yielding at least m/2. Their product in the untruncated case is at least m²/(4Δ_LΔ_R). In particular when one dimension is 1 (e.g. a star) the rectangular product still has large area.

Independently assign each left vertex of H a uniform color in [a] and each right vertex a uniform color in [b]. For a fixed color pair, let X count H edges with those colors. Its mean μ=m/P≥1. For the second moment, ordered disjoint pairs contribute at most μ², equal pairs contribute μ, and distinct pairs sharing a left (right) endpoint have joint probability 1/(a b²) (respectively 1/(a² b)). The number of ordered distinct pairs sharing a left endpoint is ≤mΔ_L, and sharing a right endpoint ≤mΔ_R. Consequently
```
    E X² ≤ μ + μ² + [mΔ_L/(a b²)] + [mΔ_R/(a² b)]
           ≤ 4 μ²
```
by the chosen dimensions. Cauchy–Schwarz applied to X·1_{X>0} implies Pr(X>0)≥1/4. Use K=ceil(16 ln(2E)) independent colorings: the probability that a **fixed** pair is missing in every coloring is ≤(3/4)^K, and a union bound over P≤E pairs makes simultaneous coverage probability ≥3/4. We do not need a single coloring to contain every pair. Verify the cover by scanning all K·m edges and saving one actual edge/coloring witness per color pair. If it fails, sample again, in O(E polylog E) expected-time setup. Consequently this structural part is Las Vegas, no distributional assumption on G_E. Color all vertices outside H arbitrarily (including ones in G_E that were deleted from H), but use only exact recorded witness edges of H.

This proof is a direct degree bucketing plus second moment argument, no nonconstructive expansion theorem or physical copies of an edge. A routine using any arithmetic/circuit architecture, including off-mask products or cancellations, is covered. The previously pinned affine mask is stronger at the combinatorial interface because there is a single explicit injective quotient producing exactly E logical outputs; see d45f11f7…. For a general mask a color pair may occur repeatedly or only in another coloring; redundant edges are **not added/subtracted** when decoding.

## 3. From marked dots to arbitrary rectangular min-plus, with exact cost

In a dense rectangular a×w×b min-plus block, entries are finite integer weights in [−M,M] or +∞. For each of the K markings, feed the physical X-row of color i the same vector as logical row i, and physical Y-column of color j the same vector as logical column j. The recorded witness edge computes exactly the logical pair's positive dot. Encode finite weights of the left and right vectors as, respectively,
```
  2^(−g(Aᵢℓ+M+1)+2),      2^(−g(Bℓⱼ+M)),    g=ceil(log₂ w)+4
```
and encode +∞ by zero. If m_ij is the min-plus output and h=−m_ij−2M−1 then exact S lies in [2^(gh+2), w2^(gh+2)], and every factor-two answer z has gh+1≤floor(log₂ z)<g(h+1). The integer output is −floor(e/g)−2M−1 for stored normalized exponent e, or +∞ if z=0. Division is true floor even for negative e. These are binary powers ≤1, the largest encoded exponent magnitude O((M+1)log(2w)) is polynomial and fits O(log E) storage under the size hypothesis. No decoded large powers are ever expanded. Correct rounding gives the factor-two guarantee by monotonicity between the flanking powers of two. This repeats the elementary leading-exponent version of the exact-integer encoding of Alon–Galil–Margalit, [*On the Exponent of the All Pairs Shortest Path Problem*, §2](https://web.math.princeton.edu/~nalon/PDFS/agm1.pdf); no priority claim for that classic scalar technique.

**Input-copy cost guard (even with physical materialization).** The problem already has an unconditional Ω((|L|+|R|)w) worst-case input-probe lower bound, even for factor-two outputs. For the left array, run on X≡0,Y≡1. If any one nonisolated X entry is changed to 1, some selected output becomes positive rather than zero. A deterministic correct routine must therefore read every X coordinate on the zero instance. For a randomized algorithm correct jointly on all outputs with probability ≥2/3, couple the two inputs using the same random coins. The output transcripts cannot differ unless that cell is probed, whereas the required output at the affected edge differs with statistical distance at least 1/3. Thus each left cell is read with probability ≥1/3 on the zero instance, giving the same expected order; interchange sides for the right-cell bound. Summing the two separate lower bounds changes only a constant since max(|L|,|R|)≥(|L|+|R|)/2. These are allowed unit powers/zero. If the proposed uniform T(E,w) exists, (|L|+|R|)w=O(T(E,w)), and so it is safe to materialize every physical clone, one ordinary encoded vector entry per lane, with only polylog arithmetic overhead. This keeps the claimed total for every mask, including stars. In a read-only input model, virtual alias copies also suffice: read (vertex,lane) using the color map; if a routine may write input, a balanced-tree sparse overlay with normal word semantics costs polylog overhead per active probe. This alternative needs no unvisited input allocation. The conclusion does not rely on that alternative. Output routing reads E results or less and costs O(E polylog E) each marking. Allocate the quotient witness table once and reuse across every block and APSP squaring.

## 4. Square tiling and scope

For logical n≥max(a,b,w), partition square dense min-plus row, column and inner indices into blocks of lengths a,b,w respectively, padding only at boundaries. There are O(n³/(P w)) block multiplications. Take entrywise minimum across inner blocks. With K=O(log E) and P≥E/polylog E, total time is
```
   O((n³/(P w)) (T(E,w)+E) polylog E + E polylog E)
     ≤ O(n³ [E^−δ + 1/w] polylog n).
```
The setup is dominated by this bound in the stipulated sizes (or add it explicitly). The output and any ordinary stores to the logical n×n buffers also fit. Add zero self-loops and use O(log n) min-plus squarings. With no negative cycles, ≤n−1 edges suffice for each shortest path; the intermediate squarings keep all finite weights polynomial in n. See [Vassilevska Williams and Williams](https://dspace.mit.edu/entities/publication/5278d12c-b1d2-48f8-b033-8f357c19fe52) for the standard APSP/distance-product setting. If the conjectural selected routine permits two-sided bounded error, amplify its whole-output correctness on each fixed call using independent runs and take medians after the **discrete** min-plus readout; it suffices to union bound over polynomially many calls. Las Vegas covering verified by witness edges adds only ordinary randomness, not numerical error. State the randomized APSP conjecture, not a deterministic-only one, for general masks.

This lower only concerns a per-instance uniform guarantee of relative output accuracy and total word time; it does not refute exact **ring operation counts with unbounded-exponent scalar arithmetic**, exact fixed-point bounded-grid tapes, smoothed ordinary floating upper bounds, or algorithms that only guarantee a normwise global accuracy. The quotient uses copies of physical input vectors equal by construction, never an illegal merger inside a physical dense-call competitor with arbitrary data. No conclusion that graph-masked arithmetic is PSPACE-hard or general FMM exponent is bounded below. Novelty is limited to this scoped combination and not assumed without further literature review.

## 5. Reproduction

Run `python3 verify_all_masks_succinct_float_apsp_barrier.py`. It replays degree-bucket selection, rectangular color cover/witness routing, exact Fraction exponent decoding, and private writes to virtually aliased input rows. Mask fixtures include two opposite high-degree stars, a matching, complete bipartite, a heterogeneous random graph, disjoint bicliques, and pure stars on either side. Exhaustive small labelings check the first and second moments and success bound directly; a differently shaped padded end-to-end APSP replay checks the reconstructed distances against independent Floyd–Warshall on a random signed graph with no negative cycles. The code only replays finite facts; the exponent lower is conditional on the APSP conjecture.
