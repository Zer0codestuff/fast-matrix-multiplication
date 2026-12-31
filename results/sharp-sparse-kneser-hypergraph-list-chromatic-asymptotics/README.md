# Sharp list-chromatic asymptotics throughout the sparse Kneser regime

**New proof, awaiting independent release review.** Pure finite combinatorial existence, not an algorithm, implementation, experiment on a GPU, or measured hardware claim. Includes graphs and genuinely higher-uniformity hypergraphs.

## 1. Statement

Let `KG^r(n,k)` be the hypergraph on the N = C(n,k) distinct k-subsets of [n], with edges consisting of r pairwise disjoint k-sets. Its list chromatic number ch is the least integer m such that every assignment of m-element ordinary color lists has a choice of a color at each vertex with no monochromatic edge. Here all logarithms are natural.

**Theorem.** For every joint sequence of integer parameters n → infinity, k,r ≥ 2, q=n/k → infinity, and log r=o(log q), write

    D = log(N/n),  s=r-1,  lambda=s[-log(1-k/n)].

Then

    ch(KG^r(n,k)) = (1+o(1)) D/lambda.

In particular, for graphs (r=2) this determines the leading asymptotic for every sequence 2 ≤ k=o(n), including the formerly open range starting at order sqrt(n). For fixed k ≥ 2 and fixed r the leading expression is (1-1/k)n log(n)/(r-1); for k→infinity and fixed r it is n log(n/k)/(r-1). The theorem also gives the same respective equivalents when r grows subject to log r=o(log q), with the displayed factor r-1 retained. It does not assert the dense regime k proportional to n, the endpoint r comparable to n/k, an efficient list-coloring algorithm, or exact finite choice numbers.

The key is a count of **all maximal independent families**, coupled with convex avoidance of all eligible colors rather than a bound on a cover's least-covered fraction. This avoids imposing any regularity on the independent families. A second, separate color-reserve argument removes the asymptotic fixed-k loss of the usual star-cover upper bound.

## 2. Finite maximal-family and list-count theorem

Suppose n≥rk, put h=floor(n/k), p=s/h, M=C(n,sk), B=C(rk,k). For any integers u≥ell≥1 let d=ceil(pu). We prove the sufficient condition

    N C(u-d,ell)/C(u,ell) > u B log(M+1)  ==>  ch(KG^r(n,k)) > ell.   (1)

Here C(a,b)=0 for 0≤a<b. All families in the proof are finite, and uniform choices below are counting measures on finite products.

### Maximal independent families

Let F be inclusion-maximal among families containing no r pairwise disjoint k-sets. It contains s pairwise disjoint sets: otherwise adding any absent k-set would keep it independent, whereas the full family is not independent (n≥rk).

Form U from the unions of every s pairwise disjoint members of F; every U in this collection has size sk. Then

    F = {A in C([n],k): A intersects every U}.

Indeed an F-member cannot be disjoint from such a union, and adding a nonmember to F must create an edge containing that new vertex. Choose an inclusion-minimal subcollection U_1,...,U_b giving the same intersection description. For each i, by minimality there exists a k-set W_i disjoint from U_i and meeting every U_j for j≠i. Consider a uniform permutation of [n]. The event that every member of U_i precedes every member of W_i has probability 1/C(rk,k). Two such events are disjoint: for i≠j take a in U_i ∩ W_j and b in U_j ∩ W_i. They are distinct since U_i ∩ W_i is empty; the two events would imply opposite orders of a,b. Thus b≤C(rk,k)=B. This is the elementary Bollobas set-pairs argument. A padded ordered tuple of B choices, one of M possible sk-sets or a dummy symbol at each position, describes each maximal F. There are at most (M+1)^B maximal F.

Every independent F (maximal or not) also has |F|≤pN. To see it, partition a uniformly ordered [n] into h successive k-sets, discarding the remainder. Each block is a uniform k-set, while at most s of these pairwise disjoint blocks belong to F. Taking expectations gives h|F|/N≤s. This does not require the exact matching-number extremal theorem or any matching algorithm.

### Convex list avoidance

Count all assignments of ell-element subsets of a common u-color palette, independently and uniformly at each vertex. Any proper coloring has each color class independent, and every such class (even an empty one) extends to a maximal independent F_c. Hence the existence of a proper coloring requires all vertices' lists to hit one common tuple (F_1,...,F_u) of maximal families.

Fix such a tuple, write m_A for the number of its families containing vertex A, and let

    g(j)=C(u-j,ell)/C(u,ell),  0≤j≤u.

The fraction of lists at A missing every eligible color is g(m_A). The function g on the integer lattice is decreasing and discretely convex: its successive decreases are C(u-j-1,ell-1)/C(u,ell) for j=0,...,u-1, a nonincreasing sequence. Its piecewise linear interpolation is therefore convex and decreasing. Since the mean of m_A is at most pu, Jensen implies

    sum_A g(m_A) ≥ N g(ceil(pu)).

The fraction hitting the tuple at every vertex is the product of the per-vertex hit fractions, and is bounded above by exp(-N g(d)), using 1-x≤exp(-x). There are at most (M+1)^(uB) tuples. The union of the successful list assignments over all tuples has fraction strictly less than 1 under (1). Some literal list assignment then has no proper choice. This proves (1).

## 3. Asymptotic lower bound, including all growing k

Under the theorem's hypotheses, r=q^{o(1)}, rk/n→0, p→0, and lambda_*=-log(1-p) satisfies lambda_*~lambda~sk/n because floor(q)~q. Fix 0<epsilon<1. Set

    ell = floor((1-epsilon)D/lambda_*),
    t = ceil(log n), u=t ell, d=ceil(pu).

For large n, t≥2 and ell→infinity (the lower bound on D below gives D→infinity). Literal sampling without replacement gives

    g(d) = product_{j=0}^{ell-1} (1-d/(u-j))
         ≥ (1-d/(u-ell+1))^ell.

Indeed d/(u-ell+1) ≤ p+(p+1/ell)/(t-1)≤1/2 eventually. On [0,1/2] the derivative of log(1-x) is at least -2. Consequently

    log g(d) ≥ -lambda_* ell - 2(p ell+1)/(t-1)
             ≥ -(1-epsilon)D-o(D),

where p ell≤D and t→infinity. In particular

    N g(d) ≥ n exp(epsilon D-o(D)).                              (2)

To compare this with the entire logarithmic tuple count, use q^k≤C(n,k)≤(eq)^k (the lower bound follows from termwise ratios (n-i)/(k-i)≥n/k; the upper from k!≥(k/e)^k). Thus

    D ≥ (k-1)log q - log k ≥ (k-1)(log q-1), 
    ell ≤ D/p ≤ n log(eq)/s.

For every joint sequence at issue, log k≤k-1, k log q=O(D), log n=log q+log k=O(D), and log log n=o(D). Also

    log B ≤ k log(er)=o(D),
    log log(M+1) ≤ O(1)+log r+log k+log log(en)=o(D),
    log u ≤ log n + O(log log n).

Here the first two bounds used B≤(er)^k and M≤(en)^(sk), respectively, and log r=o(log q). Combining,

    log(u B log(M+1)) ≤ log n + o(D).

This and (2) establish the strict finite criterion (1) for all sufficiently late parameters of every allowed sequence. Since epsilon was arbitrary and lambda_*~lambda, the asymptotic lower coefficient is at least 1.

## 4. Upper bound without losing fixed-k constants

Fix an arbitrary m-list assignment; the union of its lists is finite. We describe finite probability measures only to prove existence of a proper choice.

### Growing k

For every ordinary color independently choose an ordered tuple of s elements of [n], allowing repetitions. A vertex may take that color if it contains at least one of its centers. A color class made of such vertices cannot contain r=s+1 disjoint sets: choose one contained center for each, and a repeated center would contradict disjointness. For each vertex, the probability of missing all its m colors is (1-k/n)^(sm)=exp(-lambda m). The union bound proves that

    m = floor(log N / lambda)+1

suffices. This is the usual star-cover argument (for graphs attributed below), generalized to s centers. For k→infinity, log n/D→0 by the inequalities in §3, and this gives limsup ch/(D/lambda)≤1.

### Fixed k, including growing r

Now k≥2 is fixed. Then s=n^{o(1)}, D~(k-1)log n, and lambda~sk/n. Set theta=1/log n and P=1-(1-k/n)^s=1-exp(-lambda)~lambda. Independently designate each palette color reserve with probability theta; for every other color independently choose s centers as above. Put

    m = ceil((D+log s+4 log log n)/((1-theta)P)),
    T = floor(n/(8s)).

We have m~D/lambda, T≥1 eventually, and the number R of reserve colors on each list is binomial(m,theta) with mean mu=theta m≥n/(3s) eventually, since (k-1)/k≥1/2. Initially color every vertex whose list contains a hit nonreserve color, leaving the others uncolored. The expected number left is at most

    N(1-(1-theta)P)^m ≤ n/[s(log n)^4].

Markov's inequality implies that the probability of leaving more than T uncolored tends to zero (T~n/(8s)). Further, T≤mu/2 eventually. The probability of R<T for a specified vertex is at most exp(-mu/8): Markov applied to exp(-R) gives

    Pr(R≤mu/2) ≤ exp(mu/2)(1-theta+theta/e)^m
              ≤ exp(-(1/2-1/e)mu) ≤ exp(-mu/8).

Because mu≥n/(3s)=n^{1-o(1)} and N≤n^k, a union bound shows the fraction of assignments where any vertex has fewer than T reserve colors tends to zero. Thus some designation and center assignment leaves at most T vertices uncolored and gives every vertex at least T reserve-list options. Color the remaining vertices sequentially by pairwise distinct reserve colors: at each step fewer than T have been used. They cannot interfere with nonreserve colors, and each reserve color is used at most once. This is proper, proving the upper bound along every fixed-k sequence.

Any sequence under the theorem's hypotheses violating the asserted upper limit admits an infinite violating subsequence. That subsequence has either an unbounded-k subsequence with k→infinity, or a further subsequence on which k is fixed. Both were just ruled out. Therefore the upper limit is at most 1 throughout the joint regime. Together with §3 the theorem follows.

## 5. Current primary-art comparison and scope

- Bulankina and Kupavskii, *Choice number of Kneser graphs*, arXiv:2108.00502v2 (Discrete Mathematics 2022), [direct full text](https://arxiv.org/pdf/2108.00502). Theorem 1 gives the n log(n/k)+n upper bound by one uniform center per color; this is explicitly credited in §4. Theorem 2 gives order n log n for smaller k separated below sqrt(n) by a power; immediately afterward **Problem 1** asks for the asymptotic choice number when k is at least of order sqrt(n) but o(n). The present proof covers that range with the leading coefficient 1, plus the small-growing and fixed-k regimes with matching constants.
- Inozemtsev and Kupavskii, *Two questions on Kneser colorings*, arXiv:2405.08797v2, [direct full text](https://arxiv.org/pdf/2405.08797), Discrete Mathematics 2026, DOI 10.1016/j.disc.2025.114842. Theorem 4 gives a sharper Ω(n log n) lower bound for 3≤k≤sqrt(n/(1+epsilon)) with fixed epsilon>0. Its §2.4 uses finite list counting and a cover of independent sets by larger structural families. The present distinct approach counts maximal families via set pairs, uses exact convex hypergeometric avoidance despite arbitrary eligibility distribution, and tunes the palette to achieve the leading coefficient. It requires no near-sqrt(n) structural theorem and extends to the stated hypergraphs.
- Alon, Frankl and Lovasz, *The chromatic number of Kneser hypergraphs*, concerns the ordinary (not list) chromatic number, as do the current general chromatic-number extensions. No improvement to the ordinary chromatic problem is claimed.
- Targeted current primary arXiv/GitHub/2025–26 searches immediately before the proof and before freezing did not identify an equal sparse-regime leading-asymptotic theorem; this is not an exhaustive theorem of novelty. A related 2026 Kneser-type digraph manuscript by Gil and Harutyunyan is not the same hypergraph model. No claims are made about the impractical runtime of the finite combinatorial verification or existence proofs.

## 6. Reproduction

The dependency-free verifier `verify.py` enumerates finite maximal-independent families and their minimal-intersection certificates, checks literal set-pair witnesses and the partition density bound, tests actual list assignments against direct proper choices and maximal-family tuple coverage, and checks exact binomial discrete convexity, Jensen, product bounds, centers, and selected integer sufficient finite lower certificates. These are exact finite controls, not proof by experiment or an implementation intended for deployment. Run `bash replay.sh` to validate all source hashes and reproduce the committed JSON byte-for-byte.
