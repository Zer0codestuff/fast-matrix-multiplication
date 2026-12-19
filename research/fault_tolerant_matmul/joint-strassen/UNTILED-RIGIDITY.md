# Minimum detectors and an adaptive barrier for untiled recursive Strassen

Keep the original 7^h products of recursive Strassen at n=2^h, h≥1. Additional products may use any joint bilinear measurements of the original inputs; their factors and stopping time may depend on previously received measurements. As in JOINT-STRASSEN.md, the decoder sees the possibly wrong product values and has no separate nonlinear feedback from the inputs.

Three results hold.

1. **Minimum detector rigidity, over every field.** A full-support coefficient vector in the original dyad span attains matrix rank n if and only if it is the coefficient vector of a rank-one scalar contraction of the true output. Here full support means the coefficient of every original product is nonzero.
2. **Adaptive worst-case lower bound, over every infinite field.** Correcting one arbitrary failed product, including a failed additional measurement, needs at least

       n + max(2, ceil(3n/(368 log₂ n)))

   additional products on some path. More precisely, the second term may use ceil(3n/[16(12h+11√h)]) in place of its simpler conservative bound.
3. **Sharper bound for a clean-optimal controller.** If the all-zero path uses exactly n extras, its worst case needs at least

       n + max(2, ceil(3n/(32√log₂ n)))

   extras. At n=2 the adaptive optimum is exactly four extras, the same as the fixed optimum.

The fixed optimum is 2n extras for one fault, as proved in JOINT-STRASSEN.md. Thus the results do not settle the untiled adaptive optimum at high levels. They do show that the n+1 adaptive bound for classical multiplication does not extend to an untiled fast circuit. Strassen-tiled circuits with inner width k=o(n/log n) attain a smaller adaptive overhead n+k, with the same fixed redundancy lower bound 2n and the same asymptotic Strassen exponent. The comparison is of redundancy, not total work.

## 1. Two sets of anchors

Use the usual order of the seven base Strassen dyads, listed in strassen.py. At a local digit, B12 selects products 3 and 6; B21 selects 4 and 7. The corresponding left factors in each pair are a basis of the respective A-column subspace. Conversely A21 selects products 2 and 6, whose right factors lie in the first B-row subspace; A12 selects 5 and 7, whose right factors lie in the second.

Write β in {0,1}^h for a contracted-index vertex. The tensor power of the B12/B21 anchors gives one B column in each physical B row indexed by β. Denote it b_β. The A21/A12 row anchors give an A row a_β in the respective physical A column. Let U_β be that A-column coefficient subspace and V_β that B-row coefficient subspace.

If X is any full-support aggregate of the original dyads, its anchor column X b_β is nonzero in U_β, and its anchor row a_β X is nonzero in V_β. The n×n anchor intersection is diagonal with nonzero diagonal, being a tensor power selection of coefficients 6 or 7. Thus the anchors give n independent columns and n independent rows. Denote their respective direct-sum spaces by L₀ and R₀, and the column lines of L₀ by L_β.

## 2. Rank-n full support forces a true output contraction

If rank(X)=n, its column and row spaces are exactly L₀ and R₀. Each right line of R₀ is supported in one physical B row and nonzero on its own B anchor. Evaluation on the B anchors shows that X has no off-diagonal contracted-index blocks. Its block at β is a nonzero rank-one outer matrix C_β.

At the base, intersect the Strassen span with the contracted-index block-diagonal space. The only conditions on its old coefficients x1,…,x7 are x3=x1+x5 and x4=x1+x2. The two diagonal blocks, in matching physical outer coordinates, differ by

    (x1−x6−x7) G,    G = (1,−1)ᵀ (1,1).

Taking tensor powers commutes with the intersection of these two subspaces: choose a common basis for the intersection and extend it separately on either side. Consequently, in any block-diagonal aggregate in the h-fold span, neighboring C_β blocks along digit d differ in the space obtained by placing G in that digit and allowing arbitrary outer matrices in the other digits.

Put u=(1,−1)ᵀ and v=(1,1)ᵀ. A full-support aggregate with rank-one blocks cannot have a left block factor confined to u in digit d. If β_d=0, product coefficient 3 can be read by summing the two local rows of the local B12 column. If β_d=1, coefficient 4 can be read by summing the two rows of B21. Tensor these readings with any anchor readouts in the other digits. A local u factor would make the resulting old coefficient zero. Similarly a right block factor confined to v in that digit would make coefficient 2 for β_d=0 or coefficient 5 for β_d=1 vanish, read by the corresponding local column difference. This excludes both exceptional factor spaces, including in characteristic two.

Now quotient left by the local u factor space. The two neighboring blocks become equal nonzero rank-one matrices, so their right factors are proportional. Quotient right by the local v factor space to obtain proportional left factors. The two blocks are therefore proportional and their nonzero quotients are equal, forcing equality. The cube is connected, so every C_β is the same rank-one block. This is precisely a single scalar contraction aᵀ(AB)b. Conversely any such scalar contraction has rank n as a bilinear matrix when a,b are nonzero. Independence of the old dyads makes the coefficient vector unique.

A consequence is that any clean-optimal detector using n extra rank-one products has only one parity relation up to scale, and that relation has full support. To see the uniqueness, the n extra factors must span exactly the column and row spaces of a rank-n full-support aggregate. With those spaces fixed, all anchor columns are constrained to their original lines; the edge analysis below with zero excess identifies all scales, determining the aggregate.

## 3. Parity geometry after a nearly minimal zero path

For an arbitrary one-fault controller, take its full all-zero path. Write its number of extras as t₀=n+s. The span of this zero-path list intersects the independent old dyad span in a space K₀ of parity aggregates. The zero path must detect a fault at any old position, so the corresponding coordinate functional on K₀ is nonzero. Over an infinite field, select X₀∈K₀ with every coordinate nonzero. Use its anchors to define L₀ and R₀ as above, even when rank(X₀)>n.

At any later stage, take a **virtual list** consisting of the t₀ zero-path extras and r measurements added off that path so far. The parity space K is the intersection of the span of this virtual list with the old dyad span. It contains X₀. Denote the virtual left and right factor spans by L and R. Each has dimension at most n+s+r and contains its respective anchor space. No virtual value is assumed to have been observed: the virtual list only adds linear relations for organizing candidate failures.

Call β bad if L∩U_β strictly contains L_β. There are at most s+r bad vertices, since enlargements at distinct vertices are independent modulo L₀. At any good vertex the old coefficients of an aggregate X on the n anchor-support products are a single scalar λ_β(X) times the corresponding X₀ coefficients. Each λ_β is a linear functional on K.

### Edges detect different scale functionals

Fix a cube edge β_F,β_G differing at digit d. Let b_e use local B11 at this digit and the common outside anchors; let b_f use local B12. Set z=b_e−α b_f, with α chosen so that the anchor row a_βF X₀ annihilates z. The denominator at b_f is nonzero. All the other rows in R₀ annihilate z automatically, since b_e and b_f have the same physical B row. For any X in the old span, Xz is supported only in U_βF⊕U_βG.

For each choice τ of the outside old terms selected by the outside anchors, express the two local left fibers in bases (U3,U6) and (U4,U7). The first coordinate of the B11 column in the former minus the first coordinate in the latter equals x4(τ). The first coordinate of the B12 column in the former is x3(τ), and its entire latter fiber is zero. Therefore the analogous difference for Xz is

    x4(τ) − α x3(τ).

The identity is an immediate expansion of the seven products and holds for arbitrary tensor-power coefficients, not only separated ones. Call an edge dirty if X₀z≠0. On a clean edge, (x4^0(	au)=alpha x3^0(	au)), both nonzero. If both endpoints are good and their λ functionals differ, pick an X on which their values differ. Then the displayed edge difference for Xz equals ((lambda_{eta_G}-lambda_{eta_F})(X), x4^0(	au)), so Xz is nonzero.

The map X₀ restricted to the annihilator of R₀ has rank at most s. Dirty edges in a matching give nonzero vectors on disjoint vertex pairs, hence any such matching has size at most s. Likewise for any X in K, rank on that annihilator is at most s+r, because all its right factors lie in R. Choose one X generically making all distinct good-edge functionals differ. A matching of good clean edges with distinct scales has size at most s+r. The hypercube is bipartite, so each of these two edge sets has a vertex cover of size at most its maximum matching size. One direct proof takes a maximum matching, follows alternating paths from unmatched left vertices, and chooses the unreached left vertices and reached right vertices; they cover all edges and pick exactly one endpoint per matched edge.

Delete the bad vertices and these two vertex covers. The total deleted size is at most

    (s+r) + s + (s+r) = 3s+2r.

Every surviving cube component has a single common normalized coefficient functional on its anchor-support products.

## 4. A quantitative separator bound, with proof

Let A be a set of cube vertices with density a. Let H(A) be the mean of sqrt(d_A(x)) over the whole cube, with d_A(x) the number of neighbors of x in A if x is outside A, and zero otherwise. Then

    H(A) ≥ a(1−a).

An induction proves this without a cube isoperimetric theorem. Split along one coordinate into densities a₀≥a₁, put δ=a₀−a₁. In the first half, discard crossing contributions. In the second half, their incidence has density at least δ; the norm inequality for averaging the vectors (sqrt(d), indicator of a crossing) gives

    H(A) ≥ [a₀(1−a₀) + sqrt((a₁(1−a₁))²+δ²)]/2.

Writing u=a₁(1−a₁)≤1/4, one has sqrt(u²+δ²)−u≥δ²/2, by rationalizing and using sqrt(u²+δ²)+u≤2. This gives the induction step. The dimension-zero base is immediate.

If S vertices are deleted and no remaining component has more than n/2 vertices, there is a union A of components of size between n/4 and n/2 provided fewer than n/2 vertices were deleted. All outside neighbors of A are deleted. Hence 3/16≤H(A)≤|S|√h/n. In particular removal of fewer than 3n/(16√h) vertices leaves a giant component. If its size is g>n/2, apply the same bound to the union of all other surviving components to obtain

    n−g ≤ |S|(1+2√h).

## 5. Turning the giant class into an adaptive indistinguishability proof

At the full zero-path list (r=0), remove at most 3s vertices as above. Whenever 3s√h<3n/16, there is a giant class of at least n−3s(1+2√h) fibers. Normalized coefficient functionals are identical for the n original positions of each of these fibers, and equal across the class.

Along prefixes of the zero path, the parity spaces only grow. Every original position in that class has the same first activation time τ, the first extra measurement at which any parity detects it, because the normalized functionals agree on the full zero-path K₀. A detecting aggregate at that point has a nonzero selector column on every one of the class's g fibers, so its rank is at least g. It is in the span of the first τ extra dyads, giving τ≥g.

Run the all-zero path through τ−1, then choose any fixed nonzero response at τ. All original positions in the class are feasible candidates for the single fault: before τ no parity detects them; at τ at most one new linearly independent relation appears, and its last coefficient is nonzero. Choose the fault magnitude to satisfy that relation. The magnitudes are a common nonzero multiple of the reciprocals of the X₀ coefficients. Consistency with the relations is sufficient for a linear measurement system on the abstract bilinear input space to realize the transcript.

For each later query the controller chooses, include its form in the virtual list before picking its reply. If it has a giant class again, that class intersects the previously chosen giant because both contain more than half the vertices. Pick an input compatible with one position in the intersection and report its next honest value. Every original position in the new giant is compatible with the extended actual transcript: its normalized coordinate functional agrees with the chosen position on the whole virtual parity space, hence also on every actual measurement relation. Virtual measurements need not have chosen values for this argument. Feasible inputs can change while constructing the adversary's transcript; any final feasible input witnesses an actual run with one wrong original measured product. There remain distinct desired corrections, since the original Strassen output directions are pairwise nonproportional, also after tensor powering.

With worst extra budget n+ρ, s≤ρ and the number of actual off-zero-path additions satisfies

    r ≤ n+ρ−τ ≤ ρ + 3s(1+2√h).

Thus throughout such a branch, the total removed vertices in the virtual analysis are bounded by 3s+2r≤ρ(11+12√h). If ρ(11+12√h)√h<3n/16, a giant ambiguity class persists through the entire putative budget, contradiction. This proves the unconditional bound. If s=0, τ=n, and the same argument uses only 2r removed vertices, giving the sharper clean-optimal bound.

## 6. The n+1 budget is impossible, even in the smallest case

If at most n+1 extra products were allowed, the first n on the all-zero path would have to detect every one-fault output error. Otherwise an indistinguishable faulty prefix could continue for at most one more honest response, mimicked by a single fault on that last response from a zero input. The first n are therefore a minimum detector, with one full-support parity relation using every additional product. Every old-product error and every first-check-product error can realize the same nonzero final prefix response with appropriate scaling after an otherwise all-zero prefix.

The sole possible further query would have to distinguish all of these candidate output corrections. Its ability to do this does not depend on the chosen nonzero syndrome scale: every candidate amplitude scales with it, and compatibility depends only on the linear measurement relations. If it could distinguish them, using that very query as a fixed (n+1)st check would solve one-fault correction: a zero first syndrome is already safe, and a nonzero one forces the last check to be reliable. This contradicts the fixed 2n lower bound for n≥2. At n=2 the fixed technique already attains four extras, so the adaptive optimum there is exactly four too.

## Exact checks

    python3 -B verify_untiled.py

The replay checks every full-support base coefficient vector at fields of sizes 2, 3 and 5, exact tensorized edge identities through n=16, all cube subsets through dimension four for the quantitative separator inequality, and integer-safe numerical examples. The lower bound is the argument above, not an extrapolation from those controls.
