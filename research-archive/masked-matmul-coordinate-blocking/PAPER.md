# When coordinate blocking is strictly suboptimal for masked matrix multiplication

This research manuscript gives a matched separation for a fixed masked operator. It does not claim novelty for the underlying entropy method, a smaller dense multiplication exponent, or a hardware result.

## Abstract

Fix a bipartite graph G with e edges, and compute only the G-selected entries of a product with common inner width k. We study exact computation on powers of that fixed operator. We first specify the most permissive literal-coordinate dense blocking benchmark: blocks may use arbitrary row, column and inner-index sets, overlap, and compute off-mask outputs; their cost is the sum of the **dense** ranks or dense arithmetic costs of the calls. We identify its exact exponent by optimizing the known Gray–Wyner type-graph profile against the rectangular matrix-multiplication exponent. We then exhibit an infinite family of masks whose unrestricted arithmetic exponent is exactly log₂ e, but whose coordinate-blocking exponent is strictly larger for the same graph powers, width and arithmetic domain. The saving comes from a polynomial row mixer and a column-sensitive output map. It persists for uniform division-free integer tapes usable over all rings (Section 6); no claimed numerical equality for a recent dense exponent is needed for existence of the separating family.

## 1. Prior, comparison and scope

**Known combinatorial input.** Yu, Anantharam and Chen, *Graphs of Joint Types, Noninteractive Simulation, and Stronger Hypercontractivity*, IEEE Trans. Information Theory 70(4), 2024, [arXiv:2102.00668](https://arxiv.org/abs/2102.00668), Thm. 1/eq. (10), already characterize the exponential maximum number of edges from a specified joint type in a rectangle of bounded left/right sizes: it is the maximum of H(X,Y|W) under conditional marginal entropy bounds. They connect this to Gray–Wyner; their Thm. 2 gives the literal biclique rate region. We do not claim these statements as new. Section 3 explains the reduction from the type-graph profile to weighted dense blocking and includes a short self-contained proof for this application. The two extra model steps are the symmetric translate cover and the fact that allowing arbitrary inner tiling cannot lower the optimum exponent.

**Known partial multiplication.** Schönhage, [*Partial and Total Matrix Multiplication*, 1981](https://epubs.siam.org/doi/abs/10.1137/0210032), Thm. 4.1, and Vrana, [*Partial and Weighted Matrix Multiplication*](https://arxiv.org/abs/2408.15728), study reductions from total/weighted multiplication to powers of partial tensors. Li, [*Semidirect Sums of Tensors and the Matrix Multiplication Exponent*](https://arxiv.org/abs/2611.04175), Thms. 2.1, 2.11, gives untwisting/value lower tools. None is reversed here. Abboud, Bringmann, Fischer and Künnemann, [*The Time Complexity of Fully Sparse Matrix Multiplication*, SODA 2024](https://epubs.siam.org/doi/10.1137/1.9781611977912.167), Def. 1.8, identifies partially sparse all-edge triangle: after cyclic reorientation our mask is one sparse plane and the others are dense. Their worst-case single-instance Boolean and sparse-product bounds are not statements about fixed mask powers or optimal dense-block covers. We do not improve worst-case PS-AE-Triangle. Supported distributed sparse *round* bounds and sparse library timing are different models.

**Equal-scope claim.** The lower covers all coordinate dense box **covers**, including those that cannot even be turned into exact linear postprocessing, so it certainly covers exact programs made of independent coordinate dense subcalls and linear recombination. It does not cover subcalls that mix rows/columns, or whose dense cost is reduced by exploiting their own internal structural zeros. Both unrestricted and cover results are asymptotic on the identical operator, same field (or the same universal-integer arithmetic), not an ordinary-rank claim for the base tensor. Compared with paying for one dense product of both entire input matrices, the separating family has base full output plane `(2d)(7d/4)=7d²/2` and e=2d² selected outputs; compared with directly enumerating required monomials it has `ek` elementary products. We additionally compare against the **exact best** coordinate-cover exponent, not merely those two baselines. No assertion is made that every previously known unrestricted algorithm was worse on this family. The literature checked contains the ingredients above but no equal-scope matched separation was located; this is bounded search, not a proof of priority.

## 2. Definitions and main results

For E⊂X×Y nonempty, delete isolated vertices. Let `T(E,k)=Σ_{(x,y)∈E, i∈[k]} a_{xi}⊗b_{iy}⊗c_{xy}` over a field F. Its m-th Kronecker power uses edges E^m and inner width k^m. Use log₂, b=log₂ k and Ω(a,b,c) for the dense exact bilinear rank exponent with three wire exponents. Here formal arithmetic means division-free straight-line programs computing polynomial identities, including over finite fields. Its exponent is the same: one direction uses fixed-degree bilinearization; the other uses recursive powers of any fixed rank tape, counting its transforms as well. Use R̃ for ordinary asymptotic rank. For integer u,v,w≥1, `log R̃(⟨u,v,w⟩)=Ω(log u,log v,log w)` by comparison along powers and padding. Ω is symmetric, positively homogeneous, monotone, jointly convex (tensoring shapes) and separately 1-Lipschitz (partition that dimension). Flattening gives Ω(a,b,c)≥a+c and the other two analogues.

A coordinate dense cover of E^m chooses arbitrary boxes A×J×B, where A⊂X^m, J⊂[k^m], B⊂Y^m. A box pays at least the dense rank of ⟨|A|,|J|,|B|⟩. The boxes cover every elementary required triple. A missing triple cannot occur by linear postprocessing of the box computations. Conversely, if every J is full, assigning each output once suffices; no restriction on overlaps or unrequested outputs is needed.

**Theorem 1 (exact coordinate benchmark).** The limiting exponent of minimum total dense-call cost equals

```
C(E,k) = max_{p∈P(E)} { H(p) + min_{W, (X,Y)~p}
              [ Ω(H(X|W), log₂ k, H(Y|W)) − H(X,Y|W) ] } .
```

The limit holds whether the dense calls are charged in rank or formal arithmetic. The same expression is an **upper**, not a general lower, on `log R̃(T(E,k))` and on its formal arithmetic exponent. The inner minimum can use at most e+3 auxiliary values. This formula applies to arbitrary fixed bipartite output masks.

**Theorem 2 (separation).** Let α=sup{β:Ω(1,β,1)=2}>0. For every sufficiently large multiple d of four, there is an integer k and an explicit mask E_d with 2d² edges satisfying

```
log R̃(T(E_d,k)) = log(2d²) = its unrestricted formal arithmetic exponent
                  < C(E_d,k).
```

Any integer in `d^α·2^(−α/64) < k ≤ d^α` works. The interval grows without bound with d; exact numerical α need not be known. This is a strict exponential separation under powering a fixed format. Section 6 proves the same statement when the arithmetic tapes and the comparator must both be uniform division-free integer tapes, with the corresponding α_Z. The elementary published positive Coppersmith exponent suffices to ensure existence in either case.

## 3. Proof of Theorem 1

For fixed p write g(p) for the inner minimum; put a=H(X|W), c=H(Y|W), h=H(X,Y|W). All feasible triples (a,c,h), with p included as variable, are the convex mixtures of `(H(q_X),H(q_Y),H(q))` with explicit q∈P(E). The image including e−1 marginal coordinates is compact, and Carathéodory gives e+3 atoms. The value g is continuous: take limits of minimizers for lower semicontinuity; for upper semicontinuity modify the joint (X,Y,W) mass in each X,Y cell to interpolate to the new p', keeping W (rescale existing mass down, or add missing mass in a fixed bin). The perturbation tends to zero in total variation, so all entropy and Ω terms converge.

Take a joint m-type p on E. Its graph S_p comprises all pairs of words with that joint type, with `|S_p|=2^{mH(p)+O_e(log m)}`. In a box A×J×B let s=|S_p∩(A×B)|>0, and let (X^m,Y^m) be uniform on this intersection. For an independent uniform index I, use W=(I,X^{<I},Y^{<I}). The marginal (X_I,Y_I) has exactly distribution p, while

```
h = (log s)/m,   a ≤ (log |A|)/m,   c ≤ (log |B|)/m.
```

Writing b'=(log|J|)/m, dense dimension normalization and monotonicity give `(log cost)/m ≥ Ω(a,b',c)`. Inner-axis tiling gives `Ω(a,b',c)≥Ω(a,b,c)−b+b'`. Hence cost ≥ `2^{m(g(p)−b)} s|J|`. Since all |S_p|k^m triples must be covered, sum over all boxes to get cost ≥ `|S_p|2^{mg(p)}`. This covers padding, overlap, arbitrary tile orientations (the three coordinate sets have fixed wire roles) and arbitrary J. It never uses the false premise that A×B lies in the mask. Approximating any p by joint types gives the required liminf.

For the reverse, select an optimizing W and round its allocation of the m p(x,y) integer copies of each pair (x,y) among bins W, preserving all pair counts. The rounding error is uniform O_e(1/m). For one fixed word of auxiliary bin labels, let A and B have its respective conditional marginal types. Their log sizes are at most m(a+o(1)) and m(c+o(1)), and their intersection with S_p contains all pairs of joint conditional type, at least `2^{m(h−o(1))}`. These are precisely the type-graph estimates of Yu–Anantharam–Chen in the needed direction. Coordinate permutations act transitively on S_p. Uniform translates of this rectangle hit each edge with probability s/|S_p|, so greedy averaging covers all of S_p with at most `ceil((1+ln|S_p|)|S_p|/s)` translates. Compute each with full inner set and assign each output once. There are polynomially many types. For a uniform dense upper across types, round exterior exponents upwards on a fixed finite η grid, use its finitely many exponent estimates with error η, then let η→0. Monotonicity and Lipschitz bound each grid perturbation by O(η); this justifies the limsup independently of any unjustified exchange of optimizers or limits. The same grid proof uses formal arithmetic upper bounds when counting all operations.

## 4. Universal corollary and sharp benchmark obstruction

For e=|E| and N=max(|X|,|Y|), `R̃(T(E,k))=e` whenever `k ≤ (e/N)^{α/2}`. To see the upper, in the formula let W reveal X or Y with the selector included, in proportions that make `a=c=s=uv/(u+v)` for u=H(X|Y), v=H(Y|X) (zero if uv=0). Then conditional independence gives h=2s, while `s≥(H(p)−log N)_+/2`. Inner tiling and the dual exponent give `Ω(s,b,s) ≤ 2s+(b−αs)_+`. The quantity `H(p)+(b−α(H(p)−log N)_+/2)_+` is increasing in H(p) (α≤1 by flattening), hence max at most `log e+(b−α(log e−log N)/2)_+`. Output flattening gives exact lower e, since distinct pair labels have disjoint support.

This width threshold is sharp **for all padded coordinate covers** on every balanced d-regular C4-free bipartite graph. Choose p uniform on edges. If g(p)=0, conditional independence is necessary since `Ω(a,b,c)≥a+c≥h`. Each conditional product support is a contained rectangle and therefore a star, with entropy at most log d; thus a+c≤log d. By convex symmetry Ω((a+c)/2,b,(a+c)/2)≤Ω(a,b,c)=a+c, equality by flattening. So b≤α log(d)/2; necessity and the preceding universal sufficient bound match. This does not give a new lower for unrestricted non-coordinate algorithms. It identifies exactly where any genuine gain on this geometry must leave literal blocking.

## 5. Proof of Theorem 2: mixing beats the entire benchmark

Take two disjoint row groups R_1,R_2 of size d and neighbor sets B_1,B_2 of size d sharing c=d/4 columns. Let H consist of the two rectangles. Its powers compute with 2^m calls of shape d^m by k^m by d^m, so at k≤d^α its rank and arithmetic exponent are log e for e=2d². Shared B entries are allowed; disjoint output groups ensure both correctness and the flattening lower.

Pair t=d/4 rows of R_1 with t rows of R_2. Replace the two neighborhoods in each pair by the union (row u) and the intersection (row v). The untouched rows A,B have d−t members each, the new groups U,V have t each. On the column groups L=B_1\B_2, C=B_1∩B_2, R=B_2\B_1 the mask E_d is

```
              L      C      R
A             1      1      0
B             0      1      1
U             1      1      1
V             0      1      0 .
```

Column multiplicities are d−c,c,d−c. Total e remains 2d². For each old paired row (i,j), map its first-input row forms to a_u and a_u+εa_v for every inner index. Leave the second bank unchanged. Output maps in a column y are:

```
y∈L:    c_i → ε c_u
y∈R:    c_j → ε c_u
y∈C:    c_i → ε c_u − c_v,    c_j → c_v .
```

Untouched outputs are scaled by ε. In C the degree-zero contributions cancel and the ε coefficient is a_u c_u+a_v c_v; on R the only extra term is ε² a_v c_u. All identities include the same b_(inner,y) factor and hold over Z with ordered products. Thus the transformed tensor is `ε T(E_d,k)+O(ε²)`. Apply this simultaneously to m factors and take the coefficient of ε^m. It makes the asymptotic rank upper e (and arithmetic upper; see §6). Output flattening gives equality. There is no claim of a finite e-product tape.

To prove strict coordinate loss, use uniform p on E_d and suppose g(p)=0. Thus conditional laws are products on contained rectangles with Ω(a,b,c)=a+c=h. The maximal rectangles by row/column class are (A∪U)×(L∪C), (B∪U)×(C∪R), U×(L∪C∪R), all rows×C; their areas are d²,d²,7d²/16,d²/2. Every conditional entropy is therefore at most (2\log d); in any rectangle touching V it is at most (2\log d−1). V edges carry fraction 1/32 of uniform p, so at least that much mixture weight must touch V. Hence `a+c=h≤2log d−1/32`. Convex symmetry of Ω makes the balanced call at width `(a+c)/2` also output-optimal, requiring `log k ≤ α(log d−1/64)`. This contradicts the chosen k. Compactness of the minimizing W ensures strict g(p)>0, and the general padded-cover converse now proves the strict separation.

## 6. Counting all operations and uniform integer tapes

**Operations, not merely products.** Apply the fixed local linear maps on m tables one tensor axis at a time; each axis costs O_{d,k}(e^m) since all modes have size ≤e in the base format (k≤d). Instead of interpolation, use the central ring of polynomials in ε truncated at ε^{m+1}. Additions/multiplications of such polynomials cost poly(m) coefficient operations. Inside, evaluate H^m by its same 2^m dense calls under the dense formal arithmetic exponent. Extract ε^m, for total e^{m+o(m)}. This argument works over every field without new constants; if the dense tapes are integer, it works verbatim with coefficients in any associative unital ring, no field extension, division or commuting of input matrices. Formal arithmetic lower e follows since e^m pairwise distinct nontrivial output polynomials need distinct produced values (or (1,1) bilinearization and flattening). Each charged dense call’s arithmetic exponent equals its rank exponent; for integer tapes, bilinearization may be justified in the free noncommutative ring by retaining the type A-before-B (bidegree (1,1)), giving at most constant products per original multiplication gate. Counting either metric gives the cover lower.

**Uniform integer model.** Define Ω_Z with central integer coefficient tapes valid before a coefficient ring is chosen. Symmetry is of the coefficient tensor; when carried out over a noncommutative ring, the scalar algorithm always evaluates left-input forms before right-input forms. All proofs above use only tensor/box facts, so also hold with Ω_Z. To make the existence statement independent of recent stronger papers, the following adaptation of Coppersmith 1982 (published construction I) proves α_Z≥α_0=2/(5 log₂5). A positive all-ring exponent is not claimed new.

Start with the exact five-product polynomial Schönhage identity over Z with leading x² times a supported 2×3 by 3×2 product and no lower order. In M factors restrict the inner label to have Hamming weight m. Each of the `J=binom(M,m)·2^m` inner slices has `I=2^m` allowed row slots and `K=2^(M−m)` allowed column slots. Coppersmith’s dense packing chooses two fixed Vandermonde maps so those allowed subsets are invertible. Here choose nodes `t^i`, powers distinct, over Z((t)); every required Vandermonde determinant is a power of t times a unit power series with leading ±1 (all differences are `±t^u(1−t^v)`). Thus all coordinate inverse coefficients are Laurent series with **integer** coefficients. Pack each column of the desired input into its allowed row slots, and each other input row into allowed column slots, using these inverses. The fixed opposite outer transforms decode the supported product: if X=A'A and Y=BB', then XY=A'(AB)B'. They act coefficientwise in x, so the exact leading coefficient is the dense ⟨I,J,K⟩ tensor with constant coefficients in t. This whole derivation uses [the original field construction’s explicit packing and identity](https://arxiv.org/html/2612.07975v1#S4) but not its post-1982 small-field improvements.

Tensor with the shape ⟨J,I,K⟩ by permuting wires, then permute to put K² inside. This gives a rank-one polynomial tape with ≤`5^(2M)` summands over Z((t))[x] and exact leading coefficient `x^(4M)⟨N0,K²,N0⟩`, `N0=binom(M,m)4^m`. **Fix M first.** Clear negative t-degrees of individual factors by fixed nonnegative t powers on the three legs, with total L. After z powers the joint coefficient `[x^(4Mz)t^(Lz)]` is exactly the dense target on z factors, and all relevant degrees can be truncated since the shifted factors are nonnegative-degree. Extracting this coefficient yields only polynomial overhead in z over integer tapes, no uniform bound on L as M varies needed. The fixed-format recursive computation can also be performed in the two-variable truncated coefficient ring; the three mode dimensions of the target base are ≤`5^(2M)` so the cost is `5^(2Mz) poly(z)` counting additions. Take M divisible by five and m=4M/5. Then `N0=Θ(5^M/sqrt(M))`, `K²=2^(2M/5)≥N0^{α0}`, and the normalized exponent approaches two as M grows. Padding gives the desired Ω_Z(1,α_0,1)=2. This does not assert an ε-independent polylogarithmic cost bound from this Laurent construction.

**Optional numerical illustration, logically separate.** If the recent all-ring α_Z≥1/2 from Zhou–Wang, [*Rectangular matrix multiplication over arbitrary rings*, theorem `half_rectangular_multiplication_programs`](https://github.com/Hugin-Hilbert/rectangular-matmul-rings), and the recent field α_Q≤1/2 from the independent exact rectangular proof chain are used, then α_Z=1/2. Hence any even square d (e.g. d=4) and k=√d is a concrete parameter choice (d=4 has 8 rows, 7 columns, width 2 and 32 outputs). We do not need or conflate these newer proofs with the unconditional existential version. The field exponent is also proved in the [pinned Lean solution](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean#L48-L61), distinct from the challenge statement file, and is covered by [Toledo’s independent verification](https://www.carlostoledo.co/omega/). This numerical specialization does not claim that d=4's ordinary rank is 32.

## 7. Significance and verification

A complete coordinate benchmark plus a strict same-input algebraic separation is a general tool for deciding when dense blocking cannot be the right asymptotic design. The theorem concerns a restricted but broad **algorithmic architecture**, with no novelty asserted for Gray–Wyner/type-graph isoperimetry, set shifting alone, or the Coppersmith thin exponent. The separation is not a breakthrough for unrestricted dense matrix multiplication or worst-case sparse multiplication. It does not provide hardware timings or assert superiority to a finite dense-rank record. More ambitious follow-up would be a shape-independent gap for masks without special compression structure or a framework comparing all compressed graph masks; the present result does not imply either.

Run `python3 -B verify_mask.py` for six exact polynomial row-mix tests and 99 conditional type/translate cases including padded strict excess. Run `python3 -B verify_integer.py` for 154 signed Vandermonde determinants, 3,080 exact Laurent interpolation entries, and all retained coefficients of the integer Schönhage identity. These are finite cross-checks, not substitutes for the analytic proof or claims about a finite optimal rank.
