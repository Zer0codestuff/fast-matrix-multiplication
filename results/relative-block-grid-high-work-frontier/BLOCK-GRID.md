# The exact high-work law for blockwise relative matrix multiplication

24 December 2026. Extension of [COMPONENTWISE.md](COMPONENTWISE.md). This is a complete interpolation between normwise, rowwise, blockwise and componentwise true-output relative accuracy, for the high nonlinear work measure when finite-valued observations are free. The mathematical rank reduction and regularized equality below are unconditional; numerical exponent formulas import the named exact 2026 rectangular results. No assertion about real GPU timing or total cost of the free observation computation.

## 1. Statement

Partition the physical m output rows into R nonempty groups I_r and the l output columns into C nonempty groups J_c. They may be uneven, noncontiguous, and arbitrarily large. For each of the R C Cartesian blocks fix ANY norm ||.||_(r,c). For an m by k times k by l exact-real product T=AB require the joint relative guarantee, with fixed 0<epsilon<1 and success probability pi>0, for every sufficiently small input pair with T not identically zero:

    ||F_(I_r,J_c)-T_(I_r,J_c)||_(r,c)
                      <= epsilon ||T_(I_r,J_c)||_(r,c)         (1)

for every block. In particular a zero block must be returned exactly. Norms need not be the same on different blocks. Use Model F of the componentwise theorem: arbitrary finite-depth adaptive rational unrounded arithmetic, with arbitrary finite-valued measurable observations/oracles, code processing, and affine operations free. The entire discrete history tree is finite at fixed dimensions for each seed. No free oracle can return a continuous input-dependent word or arbitrary unbounded exponent/integer. W counts only unrounded multiplications/divisions. The following upper requires only finite binary comparisons of expressions each using at most 2k nonlinear products, plus affine combinations of raw words, not an arbitrary expensive oracle.

Write M(R,k,C) for the ordinary matrix multiplication tensor on the NUMBER OF ROW AND COLUMN GROUPS, with the original inner length untouched.

**Upper, every shape:**

    W <= R_real(M(R,k,C)),                                     (2)

using any exact bilinear algorithm for this sketched product. More generally the unrounded nonlinear count of any exact rational algorithm at those dimensions suffices. Deterministic bounded-depth selection with an arbitrarily large number of free binary comparisons is possible; for constant failure probability an explicit randomized selection needs only O(ml) tests per attempt, and binary quantization uses O(ml log(1/delta)) additional tests for a fixed positive grid step delta depending on the dimensions, norms and epsilon. No affine work or observation-cost efficiency claim.

**Lower, k>=min(R,C), k>=2:**

    W >= c Rtilde_real(M(R,k,C)),                              (3)

with an absolute constant c, even allowing arbitrary finite-valued oracle functions, arbitrary rational high computation depth and random seeds. When R=C=1 the sharper k-1<=W<=k scalar theorem holds. For k=1 and arbitrary R,C, the sharp-order lower W>=RC/2 holds (and the same output-size lower for every k>=1, see §4). Thus (3) also holds whenever the ordinary asymptotic rank is just the output flattening rank RC, including the flat thin-inner range under the exact rectangular theorem. In remaining shapes with inner length smaller than both group counts and rank strictly above RC we claim the crop lower of §3 and the output floor, not a fully matched law.

**Exact unconditional regularized equality.** For fixed positive integer group counts R,C and k>=min(R,C), choose arbitrary nonempty physical groups and block norms at each level, with R^h row groups, C^h column groups and inner length k^h. Let W_h be the smallest high nonlinear count for the specified fixed epsilon, pi. Then

    lim_(h->infinity) W_h^(1/h) = Rtilde_real(M(R,k,C))           (4)

(unless the all-unit trivial case of an ordinary one-scalar product, for which W_h=1 and the same value is 1). The ordinary asymptotic tensor rank is not assumed known numerically. The lower follows from the crop and constant-factor tiling, the upper from the ordinary rank of M(R,k,C)^tensor h. Also exact for any fixed shape whose asymptotic rank is RC by the output floor.

For physical square n, R=n^(a+o(1)), C=n^(c+o(1)), 0<=a,c<=1, (3) always applies. Conditional on the exact rectangular exponent formula, the high work exponent is EXACTLY omega(a,1,c) at every choice of the two partition counts. In particular for equal group counts R=C=n^p, 0<=p<=1,

    W = n^(1+p+p^2/4+o(1)).                                    (5)

This continuously interpolates whole-matrix normwise p=0 (one pivot dot), componentwise p=1 (exact square exponent), and arbitrary block granularity. For rowwise relative R=n,C=1 it gives Theta(n²) high work. It depends only on the two group counts and inner length, not how wide the physical blocks are or which block norms are used. This is a theorem for the abstract oracle model, not an improvement to ordinary exact square multiplication or to total runtime when free pre-value computation is charged.

The [componentwise theorem](COMPONENTWISE.md)'s unbounded-exponent price tradeoff additionally applies to the cropped block counts by fixed norming functional postprocessing (§3); we do not assert matching upper for every b cap. Work is the main scope here. With usual coordinate-monotone block norms one can output the selected crop coordinates directly, so the prior forward-epoch communication transfer also applies with the cropped dimensions and resident operands. For arbitrary block norms the postprocessing may combine many emitted entries, so no additional communication upper or all-shape communication equality is asserted.

## 2. Simultaneous separable scalar anchors for all blocks

The key is not to compute a different arbitrary pivot dot per block. Instead choose ONE left projection per row group and ONE right projection per column group, so all block scales can be obtained by a single ordinary matrix multiplication of the smaller shape. Arbitrary blockwise maxima need not lie on a Cartesian grid of pivot coordinates.

Let L be an integer >2RC, e.g. 4RC+1. Select all coordinates of vectors p_r in {1,...,L}^(|I_r|) and q_c in {1,...,L}^(|J_c|) independently uniformly. Set

    z_rc = p_r^T T_(I_r,J_c) q_c.
    M_rc = max_(i in I_r,j in J_c) |T_ij|.

For a nonzero block choose a fixed largest entry t=T_ij with |t|=M_rc>0. Conditional on all other coordinates of p_r and q_c (and all other vectors), z_rc = t x y + a x + b y + d as a function of x=p_{r,i}, y=q_{c,j}, with a,b,d fixed. The slope t y+a has absolute value <|t|/2 for at most one integer y. For any other y it has magnitude >=|t|/2, so the strict interval |z_rc|<|t|/4 has length at most one in x and contains at most one integer. Thus

    Pr[ |z_rc| < M_rc/4 ] <= 2/L.                              (6)

No independence across blocks is needed for the union bound. There exists a common choice for which |z_rc|>=M_rc/4 in every nonzero block. Zero blocks have z_rc=0 identically. Furthermore deterministically |z_rc|<=L² |I_r| |J_c| M_rc. Hence all ratios T_ij/z_rc in a nonzero block belong to [-4,4]. This proof gives an explicit finite family and uniform constant even under severe cancellation; no probabilistic statement about input matrices.

Let P and Q be the corresponding block-supported projections, whose r-th row and c-th column are those p_r and q_c on their disjoint groups, respectively. All the anchors together are EXACTLY

    Z = (P A)(B Q) = P T Q.

For finite candidates all tests needed to check (6) are binary comparisons. Directly find a largest-magnitude entry in each block using signs and comparisons of two signed dots, each mathematical comparison pre-value using at most 2k products. Compare the signed anchor with a quarter of that maximum: the anchor itself is a length-k dot of two affine combinations of raw inputs. Thus each comparison uses at most 2k products INSIDE the free observation. No continuous anchor is returned by a comparison. Zero blocks may be detected by the signs of their entries. Exhaustive deterministic search through all choices guarantees one suitable common pair P,Q at a finite depth independent of magnitudes. Alternatively sample one choice and check, with success at least 1-2RC/L>=1/2; repeat at most a fixed number of times to meet any desired pi<1. The computation can abort on the exceptional fail-all event without any unrounded products on those attempts. Each check needs at most a constant times ml comparisons (and projections are affine). A finite history includes the chosen P,Q and signs; their coefficients are legitimate discrete-origin constants. Even if the actual free pre-value product sum implementation uses ordinary arithmetic, here it is only the mathematical observation complexity being exempted.

On each nonzero block choose fixed constants c_rc,L_rc>0 satisfying c_rc ||X||_infty <= ||X||_(r,c) <= L_rc ||X||_infty, possible by norm equivalence in the finite-dimensional real vector space. Take a fixed finite rational grid on [-4,4] with spacing delta_rc<=epsilon c_rc/(L_rc L² |I_r| |J_c|). Determine for every entry a grid approximation g_ij to T_ij/z_rc, with absolute error <=delta_rc, by comparisons of T_ij with a grid threshold times z_rc (adjust sign by known sign z_rc). Again each comparison pre-value uses no more than 2k nonlinear products; binary search suffices. Grid choices and output coefficients are finite. Errors from this ratio quantization have the explicit bound

    ||g_(block) z_rc - T_(block)||_(r,c)
        <= L_rc delta_rc |z_rc|
        <= epsilon c_rc M_rc
        <= epsilon ||T_(block)||_(r,c).                         (7)

Zero blocks are emitted as all zeros. Now, and only now, compute the R by k times k by C product (P A)(B Q) with exact unrounded arithmetic, using the ordinary selected algorithm. The operands are obtained by affine work; the decoded coefficient g_ij times actual anchor z_rc is affine in a real word with input-independent coefficient on the frozen code history. Thus this algorithm performs no other charged nonlinear high computation. It satisfies (1) with the stated worst-case high work, proving (2). The explicit approach is a generalization of the one-pivot normwise upper: with many blocks, a common separable choice is what eliminates the potentially much higher cost of separately chosen pivot locations. We do not claim the free tests themselves are practically inexpensive. All inputs are real and comparisons are exact mathematical observations.

## 3. Crop lower and the unconditional asymptotic equality

Fix one representative index i_r in each row group and j_c in each column group. Embed arbitrary A0 in one physical row per row group, zeros in other physical rows, and arbitrary B0 in one column per column group, others zero. All high operations on zero/raw-copy input words lie in the same model. The true T block is then x_rc e_(i_r,j_c) where x=A0 B0. For arbitrary block norm choose once a real linear functional f_rc on that finite block space with dual norm one and f_rc(e_(i_r,j_c))=||e_(i_r,j_c)||_(r,c)>0, by the finite-dimensional norming-functional theorem (Hahn–Banach; this is elementary norm duality). Output

    xhat_rc = f_rc(F_(block))/||e_(i_r,j_c)||_(r,c).

It costs only affine operations. On joint success (1) we have |xhat_rc-x_rc|<=epsilon|x_rc| for all blocks, even when eps is close to one and the physical norm is not coordinate-monotone. For standard max/Frobenius/entrywise p-norms just use the representative coordinate. This reduction works even for arbitrary finite-code oracles and does not assume their functions are continuous. In the formal work model appended affine output processing is free regardless of where original output entries were emitted.

Apply [the componentwise theorem](COMPONENTWISE.md) to R by k times k by C. Transpose if necessary so C<=R. For any integer 1<=C'<=min(C,k-1), cropping the representative output columns further gives

    2 W >= Rtilde_real(M(R,k-C',C')).                          (8)

This is the actual full-rank jet extraction of that theorem, not an approximation norm argument. In the unbounded-exponent counterpart, the same affine processing applies to all of its componentwise high/private price inequalities. For the communication counterpart with standard coordinate norm, select only the representative actual emissions; no extra continuous storage is needed. With an arbitrary norm, collecting the linear combination is just a work-only reduction.

If k>=C and k>=2, choose C'=min(C,max(1,floor(k/2))). Then k-C'>=k/2 and C'>=C/3. Partition the missing inner and last exterior dimensions into at most three blocks each (pad to k-C' and C'). Sum/embed the products of those at most nine smaller formats to compute M(R,k,C). Asymptotic rank is subadditive under entrywise sum and monotone under restriction, so

    Rtilde_real(M(R,k,C)) <= 9 Rtilde_real(M(R,k-C',C')).

This argument needs no preprint (Strassen spectral subadditivity, also follows by tensor-power binomial expansion of ordinary rank with arbitrary fixed slack). It holds at the fixed dimensions without continuity or tensor exponent estimates. Together with (8) gives (3) with e.g. c=1/18. The case k=1 is §4.

At tensor-power group counts (R^h,k^h,C^h) ordinary MM is exactly M(R,k,C)^tensor h, so its asymptotic rank is the h-th power of the base asymptotic rank. For k>=min(R,C) and k>=2 apply the same absolute constant lower, independent of h, physical block sizes and norms. Upper (2) uses ordinary exact rank at power h. Taking h-th roots and the definition of asymptotic rank proves (4). In the case k=1 the output floor and ordinary outer product rank RC suffice for (4). The numerical version (5) follows from the exact symmetric rectangular formula omega(p,1,p)=1+p+p²/4, also valid by continuity at p=0; the general formula uses the exact weighted support of the same preprint. The core reduction and regularized equality do not depend on these numerical formulas.

## 4. Output-size floor even at extremely short inner lengths

We give one additional unconditional lower needed for the flat inner regime; this is not obtained by merely counting final writes, since affine output computations are free and the input-dependent continuous quantities can be reused. Reduce (1) by the representative crop of §3, and restrict to the first inner coordinate. The task is now componentwise relative approximation of the outer product a_i b_j, i in [R], j in [C]. Let

    a_i=exp(-s u_i), b_j=exp(-s v_j),

where all R+C exponents independently uniform [1,2]. These are legitimate bounded real inputs. Finite-code histories can be frozen to rational output functions in these R+C physical variables. For randomized seeds truncate to common finite leaf and real-degree caps with loss <pi/4, at any fixed dimensions. For s large the same elementary leading-term estimate and strip proof as in the componentwise lemma can be used without the one-sided cancellation chart, and here no numerical readout simulation is necessary.

Specifically, each rational output on each possible leaf has numerator/denominator finite monomial supports. On the log-coordinate cube, near ties between any two distinct monomials of a fixed polynomial of size within K s^eta of the maximal log magnitude occur only in strips of thickness O(s^(eta-1)); the centers depend on coefficients but not on the raw input on that frozen leaf. Uniformly exclude them for all finite leaves, outputs, supports and seeds (finite caps), by Fubini, or the stronger relative-cancellation estimate of the preceding proof. Identically zero/undefined outputs cannot succeed. For all remaining successful points the leading numerator minus denominator exponent vector of EACH output MUST be e_i+e_{R+j}. Otherwise comparison of its leading log absolute value with -s(u_i+v_j) and the componentwise guarantee puts u,v in a further strip of vanishing volume, uniformly over all coefficients. Union over the finite possible exponent vectors and leaves, using the fixed epsilon. Thus some seed, successful regular point and reachable frozen leaf at every sufficiently large s has that simultaneous dominant-exponent property, with all nondominant terms suppressed by exp(-K s^eta). These choices may vary with s; the high work cap is uniform. No requirement of obtaining these monomials algorithmically.

At each such actual basepoint, use raw jointly affine formal directions

    a_i' = a_i (1+x X_i),   b_j' = b_j (1+y Y_j),     x²=y²=0.

Normalize each rational output by its actual nonzero basepoint value. Normalized Taylor coefficients through mixed degree xy of a polynomial after scaling by its dominant monomial coefficient converge coefficientwise to that monomial's Taylor expression, since all other terms have exponentially small relative coefficients and their degree is bounded. The denominator dominant term has constant Taylor term one, so division of these finite jets is continuous at that value. The limiting normalized rational output's jet therefore equals the jet of (1+x X_i)(1+y Y_j) by the exponent-difference property. In particular its xy coefficient is X_i Y_j in the limit. Raw perturbations are affine in the left and right banks with no mixed raw term. At every finite s the frozen rational program with W high gates supplies at most 2W fresh separated mixed terms (product/quotient Taylor), exactly as in the earlier mixed proof; code outcomes are constants. Division by each fixed basepoint output value is an output scaling and adds no mixed source. The tensor of normalized mixed coefficients therefore has output flattening rank<=2W. That rank bound is closed under coefficient limits (all larger minors vanish); the limiting tensor for the outer product has output flattening RC. Hence W>=RC/2. This elementary limit of flattening minors needs neither the exact rectangle theorem nor the full curve-selection machinery. The condition k=1, or restricting all other inner entries to zero, makes it applicable at every original k. It is not a generic information-counting inequality and would fail if unlimited continuous data could be returned by an uncharged oracle.

Combining this floor with the crop rank bound yields the stated additional matched flat region. We do not claim that the output floor alone suffices when the exact rectangular exponent exceeds the output-dimension exponent.

## 5. Prior and reproducibility

Fresh Dec24 arXiv/GitHub/2025–26/Hexagon primary gate checked blockwise/normwise/componentwise matrix-product accuracy and sketching. The adaptive Ozaki work [arXiv:2611.03158v1 §3.3](https://arxiv.org/html/2611.03158v1) measures stability relative to |A||B|, the calibrated fast GEMM planner [arXiv:2611.38484v1 §6.5](https://arxiv.org/html/2611.38484v1) explicitly uses that componentwise term-magnitude scale, and [Dumitriu et al., APA v2](https://arxiv.org/html/2610.13905v2) analyze conventional normwise weak forward stability and exactification. The classical finite-grid/diagonal scaling and random sketching algorithms are acknowledged; simultaneous integer bilinear small-ball estimate (6) is elementary. The new theorem is the exact block-granularity high-work law with **true block-output relative** guarantee and free finite code decisions, using the componentwise lower in [COMPONENTWISE.md](COMPONENTWISE.md) and the common separable anchor construction. No matching scoped prior found in fresh searches. It is not a new random sketching inequality, finite-storage matrix multiplication technique, or improvement to actual ordinary arithmetic complexity. Named numerical dependencies only the exact VVW all-field rectangular rank formula and the 9/4 square exponent (recent 2026 results); the regularized equality is unconditional. Earlier normwise and componentwise endpoint statements are part of this same theorem family, not independent publication claims.

Run bash replay.sh. Exact integer/rational controls exhaust the conditional two-variable anti-concentration bound on small coefficient families, literal simultaneous anchors on arbitrary irregular nonzero and zero blocks, per-entry ratio quantization and true normwise error bound, literal projected A/B multiplication, representative cropping, outer-product dominant-monomial mixed coefficient algebra, and constant-factor crop budget. Exact checks supplement rather than replace the proof.
