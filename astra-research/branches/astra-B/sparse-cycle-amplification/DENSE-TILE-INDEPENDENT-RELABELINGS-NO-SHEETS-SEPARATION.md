# No sheet repetition: independent relabelings of one tile suffice

Local research result. Put Q=2^m, D=2^s, N=QD and E=Q²D. Assume s/log₂ m→∞ and s≤m/120. There is a connected, simple Q-regular selected-output mask on N vertices per side that simultaneously, for every integer width 1≤w≤D^(3/10), has:

* an exact ordered circuit valid over every associative unital ring, using O(E) arithmetic and at most E+O(E·2^(−m/4000)) paired products;
* charge Ω(E·max{1,w s/m}) in the physical coordinate-preserving dense-call model. In particular for fixed positive s/m≤1/120, the comparator is Θ(Ew), matching separate dot products up to constants;
* an expected O(E) sampler (no verification of the lower comparator during the sampler); exact bounded-height integer Word RAM evaluation in O(E) including uniform circuit setup. Exactness and connectedness hold on every returned sample; the comparator holds with probability 1−o(1).

There are **no repeated sheets**. The same small lifted tile is independently relabeled on its entire left and right vertex sets at each macro pair. The linear map batches concurrently over macro pairs, even when no two physical blocks agree in their original coordinate labels. This is a different physical family from affine-incidence covers and is not asserted C4-free, nor hard for unrestricted bilinear circuits. Relative to the earlier elementary cover, in this regime the allowed width rises from 2^(s/500) to 2^(.30s), and the surplus saving is exponential in m instead of s. A degree or unstructured-random-mask algorithm is not claimed.

## 1. A single random lift controls all small **edge-pattern counts**

Choose L=floor(m/10), B=2^L, and let H be a random D-lift of K_{B,B}: between each pair of projected vertices choose an independent uniform perfect matching of D tags. Its left and right sides both have BD vertices and it has B²D edges. Sample until the untagged lift H is connected, testing by BFS. A proof of expected constant attempts: gauge away the permutations of a spanning tree of the complete base. Conditional on the original tree permutations, each of the (B−1)² non-tree permutations becomes independently uniform; if one is a D-cycle, it connects the entire common tag fiber, hence the graph. The failure probability is at most (1−1/D)^((B−1)²)=o(1). The conditioning changes every failure bound below by at most 2 for large m. It does not impose any supposedly independent law on the actual conditioned non-tree permutations.

For a finite simple bipartite graph F with k≥1 edges and no isolates, let t_F(H) be the probability that independent uniform injective placements of its left and right vertices into the corresponding sides of H preserve all its edges. For any placements, each prescribed projected edge (a,x) imposes in its D-permutation a collection of distinct constraints σ_{a,x}(i)=j. Two distinct actual edges cannot prescribe the same ordered pair and projected key; incompatible constraints have probability zero. Feasible sets of r constraints have probability 1/(D)_r. Hence, in the unconditioned lift, for every F with k≤K=floor(D^(16/25)),

    E_H t_F(H) ≤ (D−K)^(-k).

All patterns in this range fit in the two sides. There are at most binom(k²,k)≤(ek)^k bipartite patterns up to side-preserving isomorphism: choose k edge slots in a k×k array and discard isolates (surjects onto all such patterns). The unordered-edge count matters for this exponent. Markov at threshold (2e·k·D^(1/50)/(D−K))^k and union over all k gives failure at most Σ_{k≥1}(2D^(1/50))^(-k)=O(D^(-1/50)). Conditional on H connected this is still O(D^(-1/50)). Thus with that probability guarantee the *one actual chosen H* satisfies, simultaneously,

    t_F(H) ≤ p_*^k   for k≤K,       p_*=D^(−33/100).

Indeed max per-edge threshold factor is eventually ≤p_* because .64+.02−1=−.34. The claim is about noninduced injective densities, not vertex independence inside H and not equality of densities across patterns. No enumeration of patterns is done during setup.

## 2. Arbitrary physical coordinates per macro pair, and all-size rectangles

There are M=Q/B macro groups of BD physical vertices on each side. For each of the M² pairs independently sample a uniform left bijection and a uniform right bijection from the corresponding H side to that macro group; both vary independently across pairs even where the physical vertex set is the same. Put the relabeled H edges in that macro rectangle. The whole graph is simple, Q-regular, and connected: every vertex has B neighbors in each opposing macro group, and each tiled pair induces a connected graph on its two entire groups. Its E outputs partition uniquely by macro pair. No hidden duplication or input-copy rank credit is used. Gauge tables of size 2M²BD can be generated in O(E/B) expected word operations by independent random permutations.

Fix H with the property above. Let U=floor(sqrt(K)), and fix any physical vertex subsets A,B' with 1≤|A|,|B'|≤U. Given a set F of k candidate edges in A×B', the preimages in each macro pair form independent injective placements of the corresponding edge pattern F_{I,J}. Even if physical endpoints recur in different F_{I,J}, their local bijections were sampled independently, and total constraints add to k. Thus the probability all k appear is at most p_*^k. For the edge count X in this rectangle and real z≥1,

    E z^X = Σ_{F⊆A×B'} (z−1)^|F| Pr(F⊆edges)
         ≤ (1+(z−1)p_*)^(|A||B'|) ≤ exp((z−1)p_*|A||B'|).

The expansion uses k≤U²≤K; there is no corresponding MGF assertion for unrestricted large rectangles. With z=1+1/(p_*w), Markov and the union bound over all small physical rectangles and all integer w≤floor(D^.30) give, with conditional failure O(N^-13),

    X ≤ [|A||B'|/w + 8(|A|+|B'|) ln(2N)]/ln(1+D^.33/w).

For example at sizes a,b≥1 union contributes at most N^(a+b), while individual failure ≤(2N)^(-8(a+b)); sum then multiply by at most the number of widths (≤N). There were no probabilistic steps involving coordinate labels of the ring data.

Now partition both sides of any large rectangle into groups of ≤U, and sum the small envelope. The linear term becomes at most

    |A| ceil(|B'|/U)+|B'| ceil(|A|/U) ≤ |A|+|B'|+2|A||B'|/U.

As log U~.32s, log w≤.30s, and s/log m→∞, we have 16w ln(2N)≤U for all large m. The final envelope on **all rectangles** is therefore

    X ≤ [2 |A||B'|/w + 8(|A|+|B'|) ln(2N)]/ln(1+D^.33/w).

Do not sum the additive overhead by the total number of tiles: this last small-rectangle partition, independent of the original macro grid, is essential.

The [physical dense-call comparator](../../astra-C/C-FMM-937-random-lift-sharp-dense-compiler-audit.md) charges a dense call with a,b physical vertices and h virtual lanes at least max(ab,ah,bh), by its own flattenings. Regardless of output overlap/mixing, lane projections of that call debit at most X·min(w,h) toward Ew total required units. The envelope bounds the ratio of these units to charged cost by [2+16 ln(2N)]/ln(1+D^.33/w)=O(m/s). E itself is unavoidable by ordinary output flattening. This proves the claimed price, even in the presence of off-mask dense outputs, but **not** for calls mixing several distinct physical vertices into a virtual input vertex.

## 3. Fixed signed-tape circuit and compact-aspect ledger

Use the audited dense tile weight-enumerator tape (C892/C893 and DENSE-TILE-PERIODIC-COVER-OUTPUT-OPTIMAL-SEPARATION.md §1). Choose even d=2floor(7m/2500), k=2^d, giving d=.0056m+O(1). The c0=log₂(4/3) code gives bad type fraction at most Ψ≤(2^d−1)2^(−c0 L). The one-sheet tile H uses the same fixed array of D permutations for all computation columns, but the left and right raw addresses and output scatter inside each macro pair are relabeled by its gauges. For good types the tape uses one private product per output, shared ratio (w−1)/√k, and bank ratio D w² Ψ. Bad types don’t use the bank and pay at most w Ψ products/work per tile edge. Saturate all ordered D² tag-pair versions of each crossing (own projected edge's matching is insufficient). There is no data coefficient operation in the binary label field. Applying bijections changes the input/output addresses, not any coefficient or paired order.

For fixed H use its one template to batch **all** M² macro pairs. Main row exponent n=2L+s, column exponent c=2(m−L), so n+c=2m+s. Pregates use at most n+O(1) row bits and log₂(BDw) input bits, with deficit L−log₂ w. Their coefficient matrices are fixed once H is chosen. The main bank decoder input exponent is at most n minus the bank deficit

    c0 L − d − 2 log₂ w − s
    ≥ (.0415 − .0056 − .005 − 1/120)m − O(1)
    > .02256m − O(1).

The strict elementary bound c0>.415 follows from 4^200>3^200·2^83. The compact-aspect thin work cutoff n c/(n+c) has loss from n of at most

    n²/(n+c) ≤ (.2+1/120)² m/2 < .021702m.

The fixed shared-only matching decoder K has d output-row bits, log₂((w−1)√k) input bits and n+c−d+O(1) column bits. Its deficit d/2−log₂ w ≥.0003m−O(1), strictly larger than its loss d²/(n+c+O(1))≤.00001568m+O(1). Pregates have much greater gap. As usual if any true inner dimension falls much below the allowed range, pad zero inputs to the desired compact positive aspect; use one predetermined power-of-two pad for all macros. The shared decoder pads any non-dyadic count by less than a factor two. Treat w=1 separately as direct. Each linear coefficient matrix is fixed over the integers: specialize it before applying the pinned [Uznański Integral/Uniform thin theorem](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex), so every surviving internal multiply of the linear stage has one constant central factor and is not a paired data product. Any necessary transposes/permutations are on coefficient legs only and preserve the specified order. All logarithmic aspects and normalized cutoff gaps stay in fixed positive compact intervals independent of s/m. Summing three fixed linear stages, shared decoder, raw bank gathers and ordinary additions gives exact O(E) work; no attempt is made to assign zero cost to relabeling addresses. Every private, shared, bank and bad-type arithmetic multiplication is in the paired ledger. Relative excess is O(2^(−m/4000)) by the shared margin .0003m, with exponentially smaller other surplus terms.

Setup: sampling H/BFS and gauging have the sizes above; the finite-field labelling F_{sqrt k} is constructed by enumerating monic binary polynomials with an ordinary irreducibility test. Generator column conditional expectation is computed exactly using dyadic weights in the word RAM, with O(poly(L) 2^{2d}) time. The single tape template can be enumerated in poly(L)2^{8L} work from the raw ordered occurrence lists, accounting for D≤2^(m/120); this is much less than E≥2^{2m}. All gauges are read once per used address, and dense fixed-map generation costs O of the output-size ledger using the same primary RAM appendix. For bounded integer inputs H_int≤N^C, work modulo the next power of two greater than 2w H_int² and take centered representatives; constants at intermediate steps are handled modulo this ring. This gives exact O(E) word time incl setup for fixed C, independent of the numerical input values. The mask is sampled with no loop testing discrepancy properties. Directory has no executable or materialization beyond finite replay.

## 4. Prior art, falsifiers, and scope

* The factorial-moment idea and Markov/union bounds are standard probabilistic tools; no random-graph priority is claimed. [Brito, Dumitriu and Harris](https://doi.org/10.1017/S0963548321000249) study spectral gaps for random bipartite biregular graphs, including comparisons with lift models. A spectral mixing bound alone with a degree-scale second singular value does not give the small-rectangle cutoff used here. The present probability proof can be read independently.
* The signed tape and covering comparator are prior branch results. The delta is simultaneous control after independent macro relabelings of a single small graph, letting all macro pairs share one coefficient stack. The inequality for small ordered pattern frequencies is entirely independent from the arithmetic proof. It can fail for a chosen nonsampling H; a complete biclique component, conjoined-mode coordinates, or independent edge permutations in lieu of one H per macro pair cannot simply be substituted.
* [Uznański](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex) supplies strict work only for the dense **linear** maps, not an unrestricted new dense exponent. The Ω(Ew) restricted comparator at fixed density ratio prevents replicating this result with a literal dense rectangle decomposition in physical coordinates. It does not prevent nonlocal transforms.
* [Alman–Vassilevska Williams §§2.3–2.4](https://arxiv.org/html/2610.06783v1) and [Karingula–Lovett Theorem 2.1](https://arxiv.org/html/2610.15663v1) already have shared nonlocal products for arbitrary selected entries of bounded integer matrices. Their general guaranteed work expressions do not give strict O(E) with one leading paired product on these families with growing w. In particular KL's stated Corollary 2.2 includes (N²)^θ E^(1−θ) and a positive w exponent for fixed k; its generic specializations do not give O(E). This does not claim their methods cannot be specially adapted to these masks. No claim is made of first selected-entry multiplication, a generic sparse mask lower, or performance against every known algorithm.

Finite replay supplied separately; the mathematical constants are strict asymptotic comparisons, not measured Mac timings.
