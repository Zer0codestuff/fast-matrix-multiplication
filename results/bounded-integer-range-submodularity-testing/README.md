# Exponential Hamming-testing lower bounds for polynomial-range submodularity and every k-submodular domain

**Theorem (candidate; proof below).** There exist universal positive constants c, C, epsilon, m0 such that for integers k≥1 and N,R≥1, let L be the smallest positive integer with (k/(k+1))^L≤1/2. For every integer m≥m0 with

    L(2m²+2) ≤ N,       C m^5 L² ≤ R,

any randomized adaptive two-sided Hamming-property tester of submodularity on the k-partition hypercube {0,1,...,k}^N, even on the promise of integer-valued *monotone*, support-dependent functions into {0,...,R}, needs at least 2^(cm) exact value queries at constant distance epsilon. YES inputs are monotone k-submodular; NO inputs are epsilon-far even from unrestricted real-valued k-submodular functions. For k=1 this is the ordinary Boolean cube.

Consequently, uniformly in k, the lower bound is

    exp(Ω(min{sqrt(N/(k+1)), (R/(k+1)^2)^(1/5)}))

when the minimum is larger than a universal constant. In particular at polynomial range R=O(N^(5/2)) it attains exp(Ω(sqrt(N/(k+1)))); for every fixed k it is exp(Ω_k(sqrt N)). For fixed k and range R=ω((log N)^5) (up to and beyond polynomial range), no polynomial-query tester exists. These are lower bounds, not a sharp characterization at all ranges or an upper-bound solution for full k-submodularity.

## 1. Prior-art gate and precise scope

Direct primary Palit–Yoshida, *Submodularity Is Barely Testable*, 2 November 2026, [arXiv:2611.02374v1](https://arxiv.org/abs/2611.02374), [PDF](https://arxiv.org/pdf/2611.02374), Theorem 3.1, §1.2, §3: proves exp(Ω(sqrt n)) for ordinary real-valued submodularity; the construction has exponentially many fractional values. §1.2 explicitly leaves open whether submodularity into polynomial-size integer ranges can be tested using polynomially many queries, and any nontrivial testing lower bound for k≥2. Our construction uses their two-bank block-address architecture and the idea of propagating changed values on single-free-coordinate-per-block subcubes. It replaces the sign-shift grid by a one-bit complement, proves negative-center concentration, replaces the propagation kernels by balanced-direction kernels with new weighted second-moment estimates, and uses an exact nested AND-block reduction to all k and growing alphabets. Neither the old real-valued exponent nor the old architecture is a novelty claim.

Haris–Palit, *Testing k-submodularity*, [arXiv:2606.30433v1](https://arxiv.org/abs/2606.30433), [APPROX/RANDOM 2026 full primary](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2026.52), §1.4 and Theorem 1.5: asks for Hamming lower bounds, notes the embedding difficulty, and gives a bounded-integer-range monotone tester with exponential dependence on range. Its component upper bounds do not test the whole general unrestricted property. The present theorem is consistent with those small-range bounds. Seshadhri–Vondrák [arXiv:1008.0831v1](https://arxiv.org/abs/1008.0831), §§2–3, gives the older apparently optimal-up-to-log exponent ordinary square tester and change-propagation framework. The ordinary unrestricted upper exponent log gap and the sharp threshold at smaller integer ranges remain open here.

Current direct equal-scope search (arXiv, 2025–26, GitHub, December 30 2026) found no later primary matching the integer-range or k-domain lower bound. No numerical optimization, actual data, LLM or hardware claim. Hamming distance measures exactly the fraction (or specified probability) of points where values differ; bounded integer range is unnormalized. Rescaling to another norm changes the testing problem.

## 2. A one-bit integer construction under every bounded product bias

We first prove a uniform lower bound on d=2m²+2 Boolean coordinates where distance is measured by independent Bernoulli(p) coordinates, any p in [1/4,3/4]. Use two disjoint banks A,B, each with m blocks of m coordinates, and two action bits a,b. Write X⊆A,Y⊆B, s=|X|+|Y|. For each bank let pi be the m-bit vector of block parities. Draw independent uniform m-bit labels phi_A(X), phi_B(Y) for each respective subset. Define alpha(X)=(pi_A(X),phi_A(X)), beta(Y)=(phi_B(Y),pi_B(Y)), and independent fair bits theta(z) for every 2m-bit address. Put

    H_A = Ham(pi_A(X),phi_B(Y)),  H_B=Ham(phi_A(X),pi_B(Y)),
    F_A = -4 sum_i (|X∩A_i|+|Y|)^2,
    F_B = -4 sum_i (|Y∩B_i|+|X|)^2,
    D = 64 (m+1)^3.

For YES choose t(z)=theta(z); for NO choose t(z)=1-theta(z). The four raw slices are

    F_00 = F_A
    F_01 = F_A-Ds+H_A+t(beta(Y))
    F_10 = F_B-Ds
    F_11 = F_B-2Ds-H_B+theta(alpha(X)).

Set W=4m(m+m²)^2+4Dm²+m+2 and C0=4D. Add the common integer modular shift

    f(X,Y,a,b)=F_ab + W + C0 s + 2W(a+b).

For either distribution, |F_ab|≤W. All values are nonnegative integers ≤6W+2C0 m²=O(m^5). All logical control marginals are in [0,2C0], and both action marginals in [0,4W]: indeed the absolute raw control increment from a base term is ≤4m(2(m+m²)+1), from the linear term ≤2D, and from H or a table term ≤m+1; their sum is ≤C0. An action difference of two raw values is at most 2W in absolute value. Thus every input, including NO, is monotone. The common shift has zero slack on all squares.

Recall a square with bottom x and two missing coordinates i,j has slack f(x+i)+f(x+j)-f(x)-f(x+i+j). Nonnegative square slacks imply submodularity by chaining marginal inequalities, and conversely.

* Two action bits: slack H_A+H_B+t(beta)-theta(alpha). If alpha≠beta the first two sum to at least 1, hence slack is nonnegative. At any center alpha=beta, YES slack 0; NO slack 1-2theta. Call a center negative if theta(alpha)=1.
* Two controls in a slice with base F_A: if both in distinct A blocks, all terms depending on X are additive over blocks, slack zero. If both in the same A block, base slack 8 and the only nonmodular extra term involving their parities can lose at most 2. For both in B, base slack 8m and the extra H_A+t can lose at most 2(m+1). For one in A, one in B, base slack 8; the difference in an A increment of H_A between two Y values is at most 2, and t is independent of X. These arguments also cover slice 00. Swap A and B in 10 and 11; sign of H_B does not affect the bounds. All are nonnegative.
* One action and one control: the -Ds correction lowers the action increment by D. The other raw change of the action increment in one control step is bounded above by 8m(2(m+m²)+1)+2(m+1)<D. Therefore slack positive.

YES is submodular. NO has one negative square for every negative center. The integer complement, unlike a small additive shift, exactly preserves the individual distribution of every table bit, even on wraparound.

### 2.1 Adaptive indistinguishability

Fix the tester's randomness. We can couple its two runs with identical labels, sampling table entries lazily. Values in slice 01 touch beta(Y) and reveal only phi_B(Y), besides a table bit; values in 11 touch alpha(X) and only phi_A(X), besides a table bit. The other slices need no labels/table. A private implementation may expose the relevant label to the coupling (it need not be given to the tester). For an address first used in 01, set the YES table bit to a fresh fair bit U and the NO table bit to 1-U. For an address first used in 11, set both to U. Repeated same-side uses agree; each marginal table consists of fresh independent fair bits at first use, conditional on its past and labels. Thus coupled answers agree until the first address used on both sides. At such a first cross-side collision, the newly touched label on the arriving side must be fresh: otherwise that side would have touched its address earlier. Conditional on the common past, the new label is independently uniform on 2^m possibilities; matching any previously used opposite address requires one specified value. If there are Q queries, the probability of a collision is at most Q²/2^m by summing these conditional bounds. After a collision continue each run with its own correct conditional law. The acceptance probabilities differ by at most Q²/2^m, also after averaging the tester's randomness. No assumption on computational cost, adaptivity, or exact arithmetic of the tester is made.

## 3. Weighted soundness: balanced-direction propagation

Write mu for the product Bernoulli(p) measure on an m-coordinate block, and mu_A,mu_B for products across m blocks. Each of the four action patterns has probability rho_ab≥1/16. A block subset is balanced when its weight lies in [m/8+2,7m/8-2]. A bank subset is balanced if all its blocks are. Uniformly for p∈[1/4,3/4], the probability either of two banks is unbalanced is o(1) as m→∞, by the binomial tail bound and union bound.

Fix an arbitrary real submodular G on the d-dimensional cube and a fixed Y and action slice 00 or 01. Let g(X)=G(X,Y,a,b)-f(X,Y,a,b). On any cube freeing at most one coordinate of each A block, f is modular in those free bits, by its literal formula, so g is submodular on the small cube. The analogous statement holds in B for slices 10 and 11 when X is fixed.

### 3.1 Three exact propagation kernels

For a balanced source X, independently in each block choose a direction (add or delete) with probability 1/2, then uniformly choose one absent coordinate for addition or one present coordinate for deletion. Denote the union of chosen coordinates by Gamma. The three outputs are

    U+ = X union Gamma,
    U- = X minus Gamma,
    V  = X symmetric_difference Gamma,
    T  = U+(V), with fresh independent balanced-direction choices.

For T the first flip leaves every block in [m/8+1,7m/8-1], so both directions remain available. Let K_+, K_-, K_T be the (product across blocks) transition kernels. They depend on X but not on G or on any labels. They are defined on balanced source subsets, and T uses the same upward kernel at the intermediate point.

Elementary fact: if h is submodular on a Boolean cube of t≥1 dimensions and h(empty)>0, then at least half the cube has nonzero h. Induct on t. If h({last})≤0, the marginal of last is strictly negative already at empty, hence throughout its edges; each edge has a nonzero endpoint. Otherwise both restrictions at last=0 and last=1 are positive at their origins, so induction gives the result in both halves. This applies when free bits are independent fair bits.

If g(X)>0, U+ can be generated by first choosing a uniformly random absent element in each block and then independently adding it with probability 1/2. The elementary fact on each resulting small cube gives Pr(g(U+)≠0)≥1/2. If g(X)<0, the common Gamma gives g(X)+g(V)≥g(U+)+g(U-) by submodularity on its small cube. Whenever both U+ and U- have zero g, we have g(V)>0, and a fresh U+ step from V gives nonzero g with conditional probability at least 1/2. Consequently, in either case

    sum_{j=+,-,T} Pr[g(U_j)≠0 | X] ≥ 1/2.                  (1)

This is the weighted-propagation step; the balanced direction is essential because the old uniform-coordinate choice can create a constant per-block parity bias under nonfair product measure.

### 3.2 Weighted block second moments

We work in one block of size m, with a fixed desired source parity pi. Restrict sources x to be balanced and of parity pi. For a kernel j define

    s_j(u)= sum_x mu(x) K_j(x,u),
    a_j(u)= sum_x mu(x)^2 K_j(x,u)^2.

We claim uniformly for p in [1/4,3/4] and pi∈{0,1},

    sum_u s_j(u)^2/mu(u) ≤ (1/4)(1+O(1/m)),
    sum_u a_j(u)/mu(u)   ≤ (1/8)(1+O(1/m)).                (2)

The implied constants are universal. Here and below a source restriction can only decrease each nonnegative sum.

Put w=|u|, q=1-p, and

    h+(w) = (q/p) w/(m-w+1),
    h-(w) = (p/q) (m-w)/(w+1),
    g0(w) = (h+(w)+h-(w))/2.

All reachable targets are in [m/8,7m/8]. For U+, s_+(u)/mu(u) is at most 1/2 when u has source parity, by the single stay, and at most h+(w)/2 otherwise, by the w possible predecessors u-i. U- is analogous with h-. A flip V toggles parity, and its weighted density ratio is at most g0(w) when u has the opposite parity (zero otherwise), since an add predecessor contributes h+(w)/2 and a delete predecessor contributes h-(w)/2. Composing with an independent U+ gives

    s_T(u)/mu(u) ≤ g0(w)/2                            if parity(u)≠pi;
                 ≤ h+(w)g0(w-1)/2                     if parity(u)=pi.

The second upper bound comes from the w possible preceding sets u-i, all of weight w-1. These formulas are valid when those intermediate sets occur; zero contributions may be ignored.

For each of the factors 1,h+,h-,g0,h+(w)g0(w-1), its square regarded as a function of r=w/m has uniformly bounded first and second derivatives on the reachable interval for all sufficiently large m. At r=p its value is 1+O(1/m). For W0~Bin(m,p) and either parity e,

    E[1_(W0 mod 2=e)] = 1/2 + O(2^-m),
    E[(W0/m-p) 1_(W0 mod 2=e)] = O(2^(-m+1)),
    E[(W0/m-p)^2] ≤ 1/(4m).

The first two identities follow from E[z^W0]=(q+pz)^m and its derivative at z=-1. Omitting the tails outside [m/8,7m/8] costs exponentially small probability and first moment. Taylor expanding each squared factor around p, with signed linear term retained and bounded second derivative, gives parity-restricted expectation at most 1/2+O(1/m). Including the multiplier 1/4 and summing the two parities yields the first inequality of (2).

For a_+ or a_-, stay contributes (1/4) times mu-mass of the balanced source parity, at most 1/8+O(2^-m). Every other transition probability is O(1/m), and mu(x)/mu(u)≤3 since there is just one changed bit. Hence the remaining sum of mu(x)K_j(x,u) times [mu(x)/mu(u)]K_j(x,u) is O(1/m). For T there are at most two bit changes, so mu(x)/mu(u)≤9. Its largest transition probability is O(1/m): a one-bit target can be obtained by a flip then stay; a different two-bit target has at most two ordered choices of flipped coordinates; a return to the source sums first-step probabilities times an O(1/m) probability of adding back the deleted bit. The intermediate sets are balanced with the stated margin. Thus the entire diagonal sum for T is O(1/m). These estimates prove the second inequality of (2).

### 3.3 Product load bound

Fix Y (balanced), condition on phi_B and set pi=phi_B(Y). Write lambda=2^-m. For each product kernel j, define

    L_{Y,j}(u)= sum_{X balanced, pi_A(X)=pi}
                 mu_A(X) K_j(X,u) 1[phi_A(X)=pi_B(Y)].

The labels across different full subsets X are independent. Identical-source terms in the second moment have probability lambda, different-source terms lambda². Independence of blocks in mu_A and the literal product kernels therefore give, using (2),

    E sum_u L_{Y,j}(u)^2/mu_A(u)
       ≤ lambda product_{i=1}^m sum_{u_i} a_{j,i}(u_i)/mu(u_i)
         + lambda² product_{i=1}^m sum_{u_i} s_{j,i}(u_i)^2/mu(u_i)
       ≤ O(2^-4m).                                      (3)

Indeed lambda(1/8)^m=lambda²(1/4)^m=2^-4m and (1+O(1/m))^m=O(1). The bound is uniform conditional on phi_B. Let L_Y=sum_j L_{Y,j} and put it zero at unbalanced Y. Then (3) still holds with an absolute constant using (sum of three)^2≤3 sum of squares. Define L_X analogously interchanging the banks. This load includes every center, which upper-bounds the load from the subset of negative centers.

For slices 00,01 define ell_ab(u,Y)=mu_B(Y)L_Y(u); for slices 10,11 define ell_ab(X,v)=mu_A(X)L_X(v). Let nu(X,Y,a,b)=mu_A(X)mu_B(Y)rho_ab. Summing (3) over frozen banks with their respective weights and using rho_ab≥1/16 yields

    E Dload ≤ C1 2^-4m,    Dload := sum_{X,Y,a,b} ell_ab(X,Y)^2/nu(X,Y,a,b).   (4)

C1 is universal. This moment bound involves only the random labels, not G.

### 3.4 Negative centers have enough product mass

Define

    Mneg = sum_{X,Y balanced} mu_A(X)mu_B(Y)
                  1[alpha(X)=beta(Y) and theta(alpha(X))=1].

Its mean is (lambda²/2)(1-o(1)), since the two independent labels have specified required values, and the one table bit is fair. Its variance is o(lambda^4), uniformly in p. To verify this, take independent product-measure pairs (X,Y),(X',Y') and expand covariance, retaining balanced indicators. Pairs with X=X' or Y=Y' have total product measure at most 2(p²+(1-p)²)^(m²)≤2(5/8)^(m²), sufficient even with covariance bound 1. Otherwise all four relevant labels are independent. Conditional on both pairs being centers, their table addresses are the deterministic parity concatenations (pi_A(X),pi_B(Y)) and (pi_A(X'),pi_B(Y')). If these differ the two indicators are independent. If equal, covariance is at most lambda^4. The probability of equal parity concatenations is

    [((1+(1-2p)^(2m))/2)^m]^2 = O(2^-2m),

since each block's parity bias is (1-2p)^m. This proves the claimed variance. Chebyshev gives Mneg≥lambda²/4 with probability 1-o(1).

### 3.5 Distance and lower bound

Every negative center has a changed corner for any submodular G. Choose one such action corner and apply (1) in its appropriate bank, with the other bank fixed. Its total source mass times one-half is charged to changed target points; the load which ignores negativity and decision of corner only increases it. Therefore, for S={f≠G},

    Mneg/2 ≤ sum_{z∈S} ell(z)
            ≤ sqrt(nu(S)) sqrt(Dload).

This holds simultaneously for every G (no union bound over candidate functions). By (4) and Markov, Dload≤20 C1 lambda^4 with probability≥0.95. On the high-probability Mneg event this implies nu(S)≥1/(1280 C1) for every G; choose any universal epsilon in (0,1/(1280 C1)]. For sufficiently large m, at least 0.9 of NO functions are epsilon-far from submodularity. A valid tester must then reject NO with unconditional probability at least 0.9·2/3 and reject YES with probability at most 1/3, a gap greater than 1/4. The coupling in §2.1 rules this out for Q≤2^(m/2)/4. All constants uniform over p∈[1/4,3/4].

## 4. Exact orthant / AND-block lift to every k, including growing k

Set p0=k/(k+1), L minimal with p0^L≤1/2, and p=p0^L. Then 1/4≤p≤1/2 and L=Θ(k+1), with universal constants. Start with the d=2m²+2 logical Boolean hard function from §§2–3 at bias p. Use disjoint physical blocks B_i of L coordinates each, i=1,...,d, and ignore trailing N-dL coordinates.

The input is x∈{0,...,k}^N, and S=supp(x) denotes the set of nonzero labels. Let y_i=1 iff all L coordinates in B_i belong to S. Define

    h_i(s)=P_i [(L-1)s-binomial(s,2)]
    F(x)=f(y)+sum_i h_i(|S∩B_i|),

where P_i=2C0 for a logical control and P_i=4W for a logical action, as in §2. These explicit nonnegative integers bound the corresponding logical marginals in every original hard input. The h_i are nonnegative, nondecreasing and concave on 0,...,L (increment P_i(L-1-s) when going from s to s+1). Hence every lifted input is monotone on compatible extensions. Its integer range is bounded by

    6W+2C0m² + (L²/2) sum_i P_i = O(m^5 L²),

since sum_i P_i=4C0m²+8W. Universal C suffices in the theorem statement. For L=1 the corrections vanish.

When f is submodular, as an ordinary support set function H(S)=F(x) the lift is submodular. A square with two coordinates in different physical blocks either triggers the corresponding two logical activations (then its slack is the original logical square) or has zero slack if one of the additions does not trigger. Separable corrections cancel. Within the same block the only possible negative slack of f(y) comes when the two additions together complete the block and the individual additions do not; this loss is at most P_i. The h_i square contributes P_i, sufficing.

For two k-labeled tuples x,x', their k-meet retains just common matching nonzero labels, and their k-join retains each assigned label unless the two inputs assign conflicting nonzero labels at that coordinate, in which case it sets zero. Their supports are respectively subsets of supp(x)∩supp(x') and supp(x)∪supp(x'). Ordinary submodularity and monotonicity of H therefore imply the k-submodular inequality for F. This also covers k=1.

For every NO f with weighted distance at least epsilon from unrestricted submodularity, the lift is epsilon-far in uniform Hamming measure from every real k-submodular G. Here is a distributional proof, not an independence assumption about G. Independently choose an orthant by uniformly random nonzero labels for every physical coordinate. In each block B_i choose S_i^0 under independent Bernoulli(p0) membership conditional on NOT having the whole block, and set S_i^1=B_i. Independently fix trailing coordinates at uniform k-labeled values. Now restrict inputs to the d-dimensional grid indexed by y, using the fixed orthant labels at exactly the selected S_i^{y_i}, and those trailing values. All coordinates in this grid use the same compatible labels, and S_i^0⊆S_i^1. Thus k-meet and k-join within the grid are precisely logical meet and join. Restricting arbitrary k-submodular G to this grid gives ordinary submodularity in y. Subtracting sum_i h_i(|S_i^{y_i}|) keeps it submodular because that sum is modular in the logical bits. By the base NO premise, for *each* such fixed restriction the probability over independent y_i~Bernoulli(p) of G differing from F is at least epsilon.

Average over the independently sampled restrictions. In each block y_i=1 with probability p0^L, and otherwise its support has exactly the conditional proper-subset law. Its support is therefore an ordinary independent Bernoulli(p0) support, independent of the other blocks. Combining with independent uniform nonzero labels gives exactly uniform points of {0,...,k}^N, including the fixed-and-averaged trailing coordinates. The averaged distance is at least epsilon, as required. Notice the use of nested AND-blocks to overcome nonfair support probabilities and retain compatible orthants; taking two arbitrary nonzero labels as a Boolean pair would not preserve the inequality.

Finally any purported q-query tester for the k-domain can be simulated via at most q logical queries to f at the corresponding y, adding the deterministic integer correction. Enforce the hardest range m satisfying the two inequalities of the theorem and apply §3.5. This proves the stated joint lower bound. No upper claim for k-domain testing, narrow range thresholds, or other loss metrics follows.

## 5. Exact controls and reproducibility

The companion verifier checks literal integer functions/slacks and monotonicity/marginal/range bounds, the table complement and all center signs, exact rational balanced-direction kernels and row/column formulas, the parity-specific weighted moments, weighted tensor load product identities, and nested restriction/physical lift inequalities and probability laws on small cases; additional larger parameter controls use binomial rational formulas. These are reproducible finite controls of the proof's mechanisms, not a substitute for the asymptotic proof or a GPU benchmark. Run with ordinary Python 3, only the standard library, no network/device dependencies. All immutable source bytes are recorded in SHA256SUMS.
