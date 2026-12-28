# Exact asymptotic variational characterization of generic border subrank

Theorem, 2026-12-28. This is general tensor geometry, not an ordinary matrix multiplication exponent claim.

**Prior gate.** Biaggi–Chang–Draisma–Rupniewski (BCDR), [Border subrank via a generalised Hilbert-Mumford criterion](https://arxiv.org/html/2402.10674v2), Adv. Math. 2025, Prop.6, §§5–6 and Thms 2–4, establish order-d generic border subrank Theta(n^(1/(d-1))), lower constant 2 for d=3 and a weaker explicit upper. Their paper does not determine the asymptotic constant or prove this variational characterization. The 2025 [Ranks of tensors survey](https://link.springer.com/article/10.1007/s40574-025-00472-9) Question 15 asks the exact generic value. The ordinary (non-border) generic value is already known by [Pielasa–Safranek–Shatsila](https://arxiv.org/abs/2408.07550) and is not our subject. Repeated current arXiv/GitHub/hexagon search for exact generic border subrank, leading constant, and 2025–26 improvements finds no equal-scope comparator beyond BCDR. The external-slice incidence lemma and matching criterion are proved below. We do not give a closed numerical value of the variational minimum or the exact finite-n generic value.

## 1. Statement

Fix d>=3, and write g_d(n) for border subrank of a generic order-d tensor of equal local sizes n over C. For positive integer r, let P range over additive threshold sets in [r]^d with nondecreasing integer weights a_ij (in each leg) and a coordinate matching of size r:

    P = {(j_1,...,j_d): sum_i a_i,j_i <=0}.

A coordinate matching of size r is r tuples, each coordinate value used exactly once in each leg. Define

    L(P)=max_{1<=p_i<=r} |P intersect ([p_1]x...x[p_d])|/(sum_i p_i),
    C_d(r)=min_P L(P),     c_d(r)=C_d(r)/r^(d-1),
    c_d=inf_{r>=1} c_d(r).

This is a finite combinatorial optimization for each r: finitely many Boolean patterns, with additive representability a finite linear feasibility problem over rational weights (clear denominators), and matching a finite test. Then

    g_d(n)>=r  implies  n+r>=C_d(r);
    n>=2r+ceil(C_d(r)) implies g_d(n)>=r.                       (1)

Moreover lim_{r->infty} c_d(r)=c_d and

    lim_{n->infty} g_d(n)/n^(1/(d-1)) = c_d^(-1/(d-1)).        (2)

The asymptotic leading constant thus exists, with an explicit purely finite combinatorial variational formula and finite-size sandwich. The quantitative bounds

    1/d^2 <= c_d <= max_{1/d<=x<=1}
    [x^d-(1-1/d)*((d*x-1)/(d-1))^d]/(d*x)                      (3)

hold. In order three the right side is approximately .119145; in particular c_3<149/1250. Thus the exact leading constant lies between sqrt(1250/149)>2.896 and 3, compared with BCDR's 2 to sqrt(135); the analytic maximization gives approximately 2.897 as a lower. These are bounds, not a closed exact value of c_3.

## 2. Weak HM forces an actual matching via simultaneous stabilizer flags

Assume a tensor T in n^d has border subrank >=r. By BCDR generalized HM criterion, there exist ordered weight bases, and S in GL orbit of the padded identity D_r, such that T is supported on nonnegative weights, S on nonpositive weights and their zero-weight parts agree. In each mode write the independent factor bank of S as an injective map A_i:F^r -> F^n, so S=(tensor_i A_i)D_r.

For every threshold u among the coordinate weights, pull the high-weight covector flag back along A_i^T. Denote by G_i(u) the span of A_i^T of all coordinate covectors having weight >=u. These are nested subspaces of (F^r)^*, whose dimensions increase by at most the multiplicity of the newly included weight. Their full low-threshold space is F^r because A_i injects. From the support condition on S we have

    D_r(G_1(u_1),...,G_d(u_d))=0 whenever sum_i u_i>0,           (4)

as an identically zero multilinear form on those subspaces. This notation treats D_r as the coordinatewise diagonal multilinear form on the covector spaces.

Apply a common one-parameter subgroup of the stabilizer of D_r to the flags in all legs. Explicitly in each leg i use diagonal entries t^(k_i*j), labels j=1,...,r, where k_1=...=k_(d-1)=1 and k_d=-(d-1). Every label's product of scalars is 1, so (4) remains true. Take t->0 in the finite product of Grassmannians; projectivity gives limits with unchanged dimensions. Flag incidence and vanishing (4) are closed (tautological bundle contraction), so persist. Each limiting subspace is fixed by the subgroup, and all its weights within any one leg are distinct; hence it is a coordinate subspace. This is a joint flag degeneration, not a choice of unrelated coordinate pivots.

For each label j let w_ij be the highest threshold at which e_j belongs to the limiting flag in leg i. Such a level exists. For every j, sum_i w_ij<=0 by (4), otherwise evaluating on that same diagonal label contradicts D_r(e_j,...,e_j)=1. For each leg the multiset of w_ij is a submultiset of the actual n coordinate weights: each inclusion-step dimension jump is unchanged from the A_i pullback and at most the multiplicity of that threshold in the original flag. Order the labels in each leg by w_ij, with arbitrary tie orders. Replace each w_ij by the weight of the correspondingly ranked position among the FIRST r original coordinate weights. It is no larger, because the sorted selected multiset is componentwise at least the r smallest original weights. This gives a coordinate matching of size r inside the original nonpositive weight set restricted to [r]^d. In particular P is a pattern admitted in the definition of C_d(r).

This argument uses the full diagonal orbit structure, not merely its slice rank or fractional matching; it is the key additional structural necessity.

## 3. Generic dimension necessity and external-slice sufficiency

### 3.1 Necessity

For any positive sizes p_i<=r restrict the above nonpositive pattern P to its initial box [p_1]x...x[p_d]. On all these positions T agrees with the zero-weight component S0: at negative weights both are zero, at zero weights equality is the HM property. S0 is itself a limit of GL transforms of S, so has border rank <=r. Its restriction to the box belongs to the border-rank<=r variety of dimension at most r sum_i p_i, from rank-one parameterization and closure.

Choosing just p_i independent covectors in each leg (the first p_i of the weight basis) takes at most n sum_i p_i parameters. The constrained positions impose exactly |P intersect box| independent linear constraints on T for any fixed covectors and chosen box S0 data, since the product of those full-rank coordinate maps is surjective. Thus this incidence has dimension at most ambient minus the constrained count plus (n+r) sum_i p_i. If L(P)>n+r, choose a box realizing that inequality and this incidence image has a proper closure. There are finitely many possible Boolean P in [r]^d, so for generic T none of their deficient incidences can occur. Consequently an admissible matching P exists with L(P)<=n+r, proving necessity in (1). No count over full eigenbases or infinite weight lists is needed.

### 3.2 Matching may be made weight zero

For any feasible P choose one matching. Increase one mode's weight at each matched coordinate by the deficit (negative of that tuple's total, nonnegative). These increments never conflict since each coordinate in that mode is used once. Every matched tuple now has sum zero, and the threshold set before sorting is a subset of old P. Re-sort weights in each mode. For any downward closed P its initial box of given side sizes maximizes intersection among all products of coordinate subsets of those sizes (sort each subset and lower its elements). Thus L is equivalently a maximum over arbitrary boxes and invariant under permutations of coordinates. Deleting positions before re-sorting cannot increase L. It suffices to realize a minimizer with a weight-zero matching.

### 3.3 External-slice sufficiency (full argument)

Let P such a downset with zero-weight matching S. Extend weights to side n using sufficiently large positive weights outside [r]. The affine space of tensors agreeing with S on P all degenerate to the unit via this diagonal subgroup. Let H be the r^d coordinate space supported on P. For each mode select a generic b-dimensional subspace E_i of the space of other-factor slices (dimension M=r^(d-1)), using b=n-r if b<=M. If b>M a single full other-factor bank suffices instead.

Failure of projected sum of E_i tensor the full i-th factor to span H has a nonzero annihilator F in H under coordinate bilinear pairing. Stratify by multilinear ranks p_i. The projective locus of F of these ranks has dimension at most sum_i p_i(r-p_i)+|P intersect initial box p|-1: choose each factor support subspace U_i in Gr(p_i,r), and choose pivot coordinate functionals on each U_i giving an injective product coordinate restriction. For fixed U_i this determines F, and only the entries in P of that pivot box can be nonzero. Downward closure bounds their count by the initial-box count. The projectivization saves one. For each F the condition that E_i annihilates its independent p_i-dimensional slice span has codimension b p_i in Gr(b,M), or is impossible if b>M-p_i. Hence if b>=r+L(P), the combined codimension exceeds the projective locus dimension for every possible rank tuple; finitely many strata suffice, and generic E_i have no annihilator.

Choose the b single-external-coordinate slices of an actual tensor T_* in each mode (all other indices in [r]) as these E_i bases, and fill remaining entries freely outside P. The chosen slice sets are disjoint between modes. At T_* differential of product GL times the indicated affine space covers the complement of P by affine variations; external-to-internal infinitesimal row moves give exactly the projected sum of E_i tensor i-th factor, covering P. The differential is surjective. The map is dominant, and its constructible image contains a nonempty Zariski open subset. Thus n>=2r+ceil(L(P)) suffices, including b>M by the noted full-bank construction. Take minimizing P to finish (1).

## 4. Limit and universal lower bound on c_d

A block blowup of size s duplicates each weight entry s times; a matching duplicates accordingly. An initial box partially cuts at most one block in each direction. Holding all other side sizes fixed, its count is affine in a partial side inside a block, while the denominator of L is linear. Therefore the ratio is monotone or constant on each such interval and an optimum can be attained entirely at complete-block corners (allow a zero side with ratio zero, which cannot be the positive optimum). The resulting L is exactly s^(d-1) times old L.

For arbitrary N>=r take s=ceil(N/r), form the blowup of a minimizing pattern of size r, and retain any N coordinated matching labels, deleting the associated coordinates in all legs. The induced threshold has a matching, and L cannot increase: its arbitrary boxes are also boxes using the same number of coordinates in the original, and we just established the equivalence to initial-box maximization. Hence

    c_d(N) <= (r*ceil(N/r)/N)^(d-1) c_d(r).

For fixed r the multiplier tends to one, so limsup c_d(N)<=inf_r c_d(r), while liminf is at least that infimum. This proves convergence.

Every matching threshold P contains at least r^d/d positions, stronger than the initial-simplex slice-rank count. Draw d independent uniformly random labels from its matching (repetitions allowed). Consider the d cyclic permutations assigning them to the d legs. Each resulting tuple individually has independent uniform coordinates, and the sum of the weight totals of all d permutations equals the sum of the matched totals for all drawn labels, which is <=0. At least one permutation is therefore nonpositive. Taking expectations gives d*|P|/r^d>=1. Applying the full-box ratio yields c_d(r)>=1/d^2, so c_d>0.

By (1) and this positive uniform lower, the generic value g_d(n) is O(n^(1/(d-1))); also g_d(n)->infinity by sufficiency, e.g. fix r before increasing n. Since d>=3, g_d(n)=o(n). Necessity and convergence of c_d(r) give limsup g_d(n)/n^(1/(d-1))<=c_d^(-1/(d-1)). Conversely for any fixed 0<eta<1 take r=floor(((1-eta)n/c_d)^(1/(d-1))); then c_d(r)->c_d and n>=C_d(r)+2r+1 for large n, so sufficiency gives liminf at least ((1-eta)/c_d)^(1/(d-1)). Let eta->0, proving (2).

## 5. Rotating-sign exponential matching and near-sharp constant

For arbitrarily large r divisible by d, labels h=1,...,r receive weights w_i,h=B^h except at i=1+((h-1) mod d), where the weight is -(d-1)B^h. Fix integer B>(d-1)^2. The matching totals are zero. If a tuple of drawn labels has unique largest height, it is nonpositive exactly when the leg carrying this height has the negative orientation. A negative largest dominates the other positives, and a positive largest dominates all smaller negatives by the base choice. Repeated-largest tuples are O_d(r^(d-1)) in the whole box. Sort coordinate weights: lowest are negative by descending height, then positive by ascending height. As r increases, the height h/r is uniform in [0,1] and within each leg the negative orientation occupies 1/d of labels at evenly spaced heights, positives the remaining fraction. Every initial box has a continuous limiting model described below.

For side x_i in [0,1], if x_i<1/d it selects only negative labels with height >=1-d*x_i. If x_i>=1/d it selects all negative labels and positive labels of height <=s_i=(d*x_i-1)/(d-1). The unnormalized height CDF on selected labels in leg i is respectively

    F_i(h)=(h-(1-d*x_i))_+/d,
    F_i(h)=min(h,h/d+x_i-1/d).

The limiting count volume V(x) is the independent product-label measure of tuples in the box whose largest height has negative orientation. This is the limit of discrete counts normalized by r^d, also along any sequence of boxes whose p_i/r tend to x_i: the empirical sign-height distributions converge to the uniform continuous subdensities and all boundary ties/cutoffs have measure zero. One may see it directly by Riemann sums over the d evenly spaced residue classes, discarding repeated largest heights. If sum x_i>0, the corresponding normalized density tends to V(x)/sum x_i. If sum x_i->0 along boxes, normalized density tends to zero by the product box bound and AM-GM. Compactness of the side cube therefore bounds limsup c_d(r) for this construction by the continuous maximal ratio.

We may restrict the maximum to all x_i>=1/d. Indeed while x_i<1/d, increasing that side adds only negative labels at successively lower heights. The marginal contributed volume per added unit side length is at least (1/d) prod_{j!=i}x_j: conditional on the heights of the other included coordinates, the sign of their largest height has negative probability at least 1/d (at each height the selected sign distribution is either all negative or unchanged with negative proportion 1/d). If it is negative, adding another negative coordinate preserves the event regardless of height. This bound also follows by integrating the other selected labels. If x_i is a smallest side, V(x)/(sum x)<=x_i prod_{j!=i}x_j/(sum x)<=prod_{j!=i}x_j/d. Thus the derivative of the ratio when increasing a smallest side below 1/d is nonnegative. Raise all tied minimal sides together until the next side, then repeat; at most d merges reach minimum 1/d. The argument applies piecewise to the absolutely continuous volume functions; zero-volume boundary sides need not be maximizers.

With every side at least 1/d all negative labels are included. The volume is

    V(x)= (1/d) sum_i integral_0^1 prod_{j!=i} F_j(h) dh.

For fixed h, F_i(h) is concave in the side x_i on [1/d,1]. Its mean is bounded by the value at common mean x of the sides. Maclaurin's inequality on nonnegative F_i bounds the average of all d products of length d-1 by this mean raised to d-1. Thus the balanced box maximizes volume for a given sum of sides. At common x put s=(d*x-1)/(d-1). F(h)=h up to s and h/d+x-1/d thereafter. Integration yields

    V_balanced(x)= integral_0^1 F(h)^(d-1)dh
                 = x^d-(1-1/d)s^d.

This proves upper (3). For d=3 the ratio is f(x)= -5x^2/12+3x/4-1/4+1/(36x), 1/3<=x<=1. Its derivative multiplied by 36x^2 is -30x^3+27x^2-1; the unique maximum in this interval has root between .854 and .855 (derivative increases up to .6 and decreases afterwards). For a clean exact guard f is concave on [.5,1] by f''=-5/6+1/(18x^3)<0. The tangent at x=427/500 bounds the maximum there by f(427/500)+f'(427/500)*(1-427/500)<149/1250, since the derivative at that point is positive and the final rational inequality is checked explicitly. On [1/3,.5] the derivative is positive, so f<=f(.5)<149/1250. This proves the claimed rigorous numerical bracket. The variational minimum itself need not equal this construction.

## 6. Exact controls

verify.py checks cyclic sign-count identity, matching under independent threshold increases, normalized block-copy density at arbitrary box sizes, and the concrete rotating sign weight patterns against support and rank-count arithmetic. Exact Fraction checks certify the order-three numerical bound. These are finite invariants of the proof, not empirical inference. Independent hostile review and byte-identical exact replays passed. Run bash replay.sh.
