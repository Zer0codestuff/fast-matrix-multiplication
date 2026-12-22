# Dense base tiles with repeated covers: wide strictly output-linear selected products

Local research note. This variant replaces all curve, tower, and Riemann--Roch geometry by a binary selector on dense **base** tiles. The **physical** masks are random quotient lifts followed by periodic sheet covers; they are not dense base tiles and are not asserted to be C4-free.

**Statement.** Let integers m,s both tend to infinity, u=min(m,s), Q=2^m, and N=2^(m+s). There is a connected, simple Q-regular bipartite mask on N vertices per side, with E=NQ selected outputs, simultaneously for every integer width 1≤w≤2^(u/500), admitting an ordered circuit over every associative unital ring that uses O(E) arithmetic operations and at most E+O(E·2^(−u/5000)) paired products. Fix any width bound W≤2^(u/500); the mask can also be chosen with coordinate-preserving physical dense-call price Ω(E·max{1,w u/m}) at every width w≤W. In particular that price is Θ(Ew) whenever s≥c m for a fixed c>0. This is a comparator for a specific dense-call architecture, not for arbitrary bilinear circuits. The cover is samplable with expected O(E) word operations; every sample is connected and has the exact circuit, and the dense-call bound holds with high probability. No claim is made of an efficient test for that property.

## 1. Binary tile and exact signed routing

Put L=ceil(u/20), B=2^L, d=2floor(.045L), k=2^d, ell=floor(.05L), D=2^ell. Write c0=log₂(4/3). A binary linear map C:F₂^d→F₂^L can be chosen with

    Ψ = Σ_{z≠0} 2^(−wt(Cz)) ≤ (k−1)(3/4)^L.

This is the expectation over independent fair generator columns. Conditional expectation chooses the columns deterministically by testing the 2^d choices; a weight contributes 1 or 1/2 for its newly fixed coordinate, and the remaining expected factor is common. For large L, Ψ<1, so C itself is injective. For a B×B tile write its vertices as x,y∈F₂^L and split all pairs by t=x+y. The type-t pairs form a perfect matching. For z∈F₂^d set H_t(z)=t ⊙ C(z), coordinatewise. The proportion of t for which H_t is not injective is ≤Ψ, by summing the failure events H_t(z)=0. Use the ordinary dot product at bad t and no shared or bank computation for these matchings. At good t split the matching into the cosets x₀+im H_t, parametrized by z.

Equip the B×B tile with an arbitrary D-permutation array σ_{x,y}; the type and coset matching now has D copies, by fixing the left tag and choosing, separately at each position, the right tag given by σ_{x,y}. These are disjoint matchings and exhaust the lifted physical outputs. Let the F₂ geometry label the k positions by F_{sqrt k}² using any fixed binary linear identification. For w≥2 use w−1 distinct α_l in F_{sqrt k} (available for large L), and define c_l(z)=z_1+α_l z_2. Two distinct positions agree in at most one c_l. All subsequent operations are in the data ring, **not** in the label field. Write A_{i,l},B_{i,l} for the ordered data inputs at the two lifted endpoints of position i. For each lower lane l and each c_l value compute the shared gate

    (Σ_{j:c_l(j)=c_l(i)} A_{j,l}) · (Σ_{j:c_l(j)=c_l(i)} B_{j,l}).

For output i compute the one private gate

    P_i=(A_{i,last}+Σ_{l<w−1} Σ_{j≠i:c_l(j)=c_l(i)} A_{j,l}) ·
       (−B_{i,last}+Σ_{l<w−1} Σ_{j≠i:c_l(j)=c_l(i)} B_{j,l}).

Sum i's w−1 selected shared gates and subtract P_i. At i this has the w desired same-position lane products; at j≠i a same-position term appears in both contributions if c_l agrees for the unique possible l, or appears in neither. Every remaining term joins **different** positions and is canceled by a signed bank lookup. There is no transpose/reversal of the order of the factors. For a crossing between base positions x and y'=x'+t in the coset, the base type is

    x+y' = t+H_t(z+z') = t ⊙ (1+C(z+z')).

For fixed δ=z+z'≠0, its support excludes the wt(Cδ) indicated coordinates. The union of these types has size ≤BΨ. There are thus ≤B²Ψ eligible projected pairs. For each projected pair bank all w² lane pairs and **all D²** physical tag pairs. Its lifted crossing can have the tag of another matching edge, not the σ pairing on its own base edge. The eligible bank can include on-mask projected pairs; their bank use is only as a crossing. Thus the number of bank gates is ≤B²D²w²Ψ. It is not multiplied by the number of times a bank entry is reused. For w=1 use one direct product at each edge.

## 2. Arbitrary sheet count and exact connectedness

Partition each base side [Q] by prefix into groups of B, enough for at least three macro groups for large m. Let b=s−ell≥0 and Γ=Z/(2^b). Form physical edges

    (a,i,γ) → (x, σ_{a,x}(i), τ_{I(a),J(x)}(γ))

for all a,x,i,γ, with τ identity except at one special macro pair, where τ is cyclic +1. This is a 2^b-cover of the D-lift of K_{Q,Q} and a simple Q-regular graph with the stated sizes; every left/right vertex has exactly one neighbor of each opposite base label. Each macro pair and each left sheet gives exactly the B×B lifted tile of §1 with independently relabeled right sheet. As a column of a batched linear map its entry addresses change, but its coefficients are independent of γ; a physical edge determines its unique tile and left sheet.

Choose a base 4-cycle through the special macro pair exactly once; its sheet holonomy is +1 or −1. A separate 4-cycle, on four other literal base edge keys and avoiding the special macro pair, has trivial sheet holonomy. On this second cycle require its D-holonomy to be a full D-cycle. Starting at the base left vertex of the second cycle, all tags at any fixed sheet are then mutually reachable. A base path to the first cycle, its +1/−1 loop, and the reversed path change the sheet by a full generator. The tag permutation of that loop need not be identity: at the new sheet use the second loop to correct it. Thus the entire fiber at the starting vertex is reachable, and path lifting gives connectedness. Of independent uniform σ's, probability 1/D satisfies the D-cycle event. To sample this conditional law, sample three cycle-edge permutations and a uniform D-cycle (random cyclic ordering modulo rotation), solve the fourth, and independently sample everything else. Neither quotient σ nor sheet τ requires finding a graph by rejection.

## 3. Strict linear work and uniform setup

Write b₀=u−ell. For a fixed macro pair, split its sheets into batches of 2^b₀ columns; this is exact because b≥b₀. All coefficients in a batch are fixed integers, used on the same pattern σ. Put n=2L+ell (log number of outputs of a one-sheet tile). The two pregate maps can include all the needed private and shared forms but not bank factors, which are literal address reads. Their row exponents are ≤n+O(1) and the input count per side is BDw, log ≤L+ell+.04L. The main bank decoder has n output-row exponent, inner exponent ≤n−β_B L+O(1), with

    β_B = c0−.05−.08−.09 = .195037499278… .

The shared-only output decoder is compiled separately with k output rows and (w−1)√k inputs, batching all good matching cosets across all sheets in this macro pair. Its log column count is n+b₀−d+O(1), since ≥1−Ψ of the types are good. Ordinary dot products at bad t add O(B²D·2^b wΨ) work per macro pair. Form the private products and combine the three separate outputs with a constant number of operations per output.

For outer logarithms P,R, apply the pinned thin all-ring work theorem below with an inner logarithm <PR/(P+R). For the three macro maps P≤n+O(1), R=b₀, and the loss relative to n is at most

    n²/(n+b₀) ≤ (2.05)² L²/(2L+u) ≤ .191023L+O(1).

This is strictly below .195037L, and the pregate loss .96L is much larger. If necessary pad rows to the same n+O(1). For the shared decoder the loss is at most d²/(2L+u+O(1)) < .000369L+O(1), versus d/2−log w≥.005L−O(1). The logarithmic aspect ratios and the normalized strictly positive gaps all stay in fixed compact intervals. If a matrix's inner dimension is far below the cutoff, pad with zero rows to a fixed positive exponent below it; no application at aspect zero is necessary. Specialize the fixed integer leg before executing; every internal multiplication of a linear map then has one fixed central factor, never two data-dependent factors. Shared, bank and private operations are the only paired products. Consequently the O(E) all-ring work constant is independent of m,s,w and all permutations. The relative paired excess is at most

    ((w−1)/√k) + wΨ + D w² Ψ = O(2^(−.005L)),

so the claimed slightly weaker 2^(−u/5000) bound holds. E itself is unavoidable by output flattening over fields.

Uniform bounded-integer Word RAM: run the same formulas modulo a power of 2 larger than twice the maximum absolute selected output, for signed integer inputs of magnitude at most N^C, C fixed. Input/output elements each have O_C(log N) bits; only fixed ±1 queue/routing coefficients and the primary integral thin-map implementation are used. F₂^{d/2} is presented by a deterministic scan of monic binary polynomials using the ordinary finite-field irreducibility test (at most 2^{d/2} candidates, polynomial O(L) work per); construction of C by the conditional expectations above costs at most O(L²2^{2d}) word operations. For every macro pair response forms and matrix entries can be filled from the fixed tape using at most O(poly(L) 2^{8L}) operations, for instance enumerate every tape-output/ordered pair of tape-input lane occurrences, accumulating a table keyed by endpoints and lane indices. The fixed decoder coefficient arrays have ≤O(2^{5L}) entries; even the crude enumeration and per-pattern template setup are negligible against a single batch of 2^{2L+u}=2^{22L−O(1)} outputs. The primary Word RAM gate generators are bounded by linear work for each deployed map and can be reused across a macro pair's batches. The quotient graph is sampled/stored in O(Q²D), the special sheet permutation is a modular increment, and all address maps are integer shifts or array accesses. Thus the sampling and full evaluation are expected O(E) word operations, and evaluation given the pattern is deterministic. Input size is no obstacle since Nw≤E. For presented finite fields of size q_d≤N^C and output order with sheet as the fastest index one can also pack independent whole batches as in RR-SUNIT-UNIFORM-PACKED-FINITE-FIELD-SEPARATION.md; this is a transfer of an existing packed model, not required for the theorem above.

## 4. Sharp comparator and matched literature

On the quotient graph (2QD vertices), independently sample σ before conditioning. In a rectangle of two fixed physical tag-subsets of sizes A,B′, the number X of masked edges sums independent hypergeometric variables (one per base edge). For z=1+D/W, E z^X≤exp(AB′/W); indeed the factorial moments of each hypergeometric are bounded by the matching binomial moments. Markov plus a union over all subset sizes and at most (2QD)^{A+B′} choices per size gives, except probability <4(2QD)^−14,

    e(A,B′) ≤ [AB′/W + 8(A+B′) ln(2QD)] / ln(1+D/W).

Conditioning on the designated D-cycle multiplies the failure probability by at most D. For any Γ-cover and any rectangle of lifted subsets, write l_v,r_v for left/right multiplicities over quotient vertices and use at most min(l_v,r_v) edges above each base edge. Layer cake over integer thresholds proves the same envelope on final physical sizes: Σ_t A_t B_t′≤(Σ_t A_t)(Σ_t B_t′), while the linear part sums exactly. For w≤W, an unconditional direct simultaneous version can instead apply this argument at each integer w, use the union bound by ≤W and still have failure o(1). We use that stronger simultaneous version; it avoids mistakenly deriving a log(D/w) factor at small w from the envelope at W.

In the [physical dense-call model](../../astra-C/C-FMM-937-random-lift-sharp-dense-compiler-audit.md), a call on A physical left vertices, B′ physical right vertices and h virtual lanes costs at least max(AB′,Ah,B′h) over a field by flattenings and can provide at most e(A,B′) min(w,h) lane-rank units. Distinct calls may overlap or cover off-mask entries; each required output must get total w units even with linear output mixing. With h′=min(w,h), the efficiency is at most [h′/w+16 ln(2QD)]/ln(1+D/w). Since log D−log W≥.01L−O(1), this gives Ω(Ew u/m), and Ω(E) also holds by flattening. Direct per-edge dots match up to (uniform) constants whenever s≥c m. This charging says nothing about dense calls allowed to mix distinct physical rows or columns **before** multiplication, or about intrinsic unrestricted rank. The base is deliberately K_{Q,Q}; no claim about affine masks, C4-freeness or arbitrary selected entries follows.

- The code/weight bank and signed tape are already branch C892/C893. Saturating D² crossed tags, conditioning a random quotient on connectivity, and the layer-cake comparator were already used in C937 and the affine-sheet results. What changes here is the **full work bound after coordinate-random lifts**, by batching many sheets for each local D-permutation pattern, with elementary label setup and a much larger width (1/500 in min(m,s), not 2·10⁻⁹). This is not a new dense multiplication method or independent absolute priority claim.
- [Uznański, pinned primary Integral/Uniform thin theorem](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex) supplies only the fixed-matrix thin stages in this proof. A literal dense decomposition of the **physical** output problem cannot give the same O(E) work using its coordinate-preserving calls in the settings with sharp lower Ω(Ew), even if off-mask entries are permitted. Dense multiplication of the whole N×N output also generally costs Θ(N²), which is not the selected-edge number E here. This does not exclude other reductions to that theorem with nonlocal input changes.
- [Alman–Vassilevska Williams, §2](https://arxiv.org/html/2610.06783v1) and [Karingula–Lovett, Theorem 2.1](https://arxiv.org/html/2610.15663v1) already use shared nonlocal products for arbitrary selected entries and upper bounds in bounded-integer computation. Their stated runtime bounds are not O(E) with one leading paired product on these physical graphs for polynomially growing width. We neither assert an algorithmic lower bound against their architectures nor compare constants of their run time.

Verification: see replay and results beside this note. Proof only for asymptotic parameters; the finite replay is deliberately below those thresholds and tests exact identities and falsifiers rather than proving asymptotic inequalities by sampling.
