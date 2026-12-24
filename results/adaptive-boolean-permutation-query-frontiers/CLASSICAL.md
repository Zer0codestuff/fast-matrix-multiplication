# Sharp classical query-space bounds for fully adaptive Boolean matrix multiplication

24 December 2026. Companion to the adaptive quantum lower bound in [QUANTUM.md](QUANTUM.md). The common fixed expander/permutation distribution works classically, but classical switching gives a sharp conditional matching estimate. We obtain the complete square query-space and augmented cumulative frontier and the corresponding rectangular frontier up to polylogarithms.

## 0. Statement and comparison

For Boolean matrices A of shape m by k and B of shape k by l, the operation is Boolean AND-OR multiplication. A randomized sequential query algorithm has immutable raw bit inputs, arbitrary computation between queries, and a write-only output stream. It must write the final bit and its coordinate once for each output, in any adaptive order. All mutable bits and control count as space. Correctness probability is at least 2/3 on every input. Write T for the maximum number of entry queries, S for peak bits, and V for the maximum augmented cumulative query-state sum of S_a+C0 log(2+m+k+l) over actual query boundaries. All three are worst-case resource caps; V is not the memory of just the easiest run. Use natural logarithms except explicit log2.

For square n by n products, with feasible address/control space, the exact orders are

    T = Theta(n² + n³/sqrt(S+log(2n))),
    T V >= c n^6.                                                (A)

The lower bound holds for arbitrary adaptive output order. The upper tiled schedule gives V = O(T(S+log n)) with T V = O(n^6) in its nontrivial range, choosing no more than O(n²) memory. Thus the average augmented memory tradeoff is sharp as well, replacing S+log n by V/T. Both claims are about queries, not gate or wall-clock time.

For all rectangular shapes put Lambda = log(2+m+k+l) and s = V/T for nonzero T. The analogous joint frontier up to powers of Lambda is

    F(s) = k(m+l) + ml k/(sqrt(s)+s/k),       T = soft-Theta(F(s)).  (B)

For peak S replace s by S+Lambda. The same static panel/tile schedules give the joint upper with both peak and average budgets, using the smaller feasible size. In (B) soft factors are in Lambda; no fixed-bit-width hardware claim.

Primary prior gate before work and repeated Dec24: [Beame–Kornerup–Whitmeyer, SIAM J. Comput. 55(3), 2026](https://homes.cs.washington.edu/~beame/papers/quantum-matrix.pdf), Theorem 6.15 and Corollary 6.16 give exactly T=Omega(n³/sqrt(S)) and cumulative Omega(n^6/T), but only for output-oblivious computation. Their text at PDF p39 explicitly contrasts the weaker general branching-program bounds of Abrahamson; §7 explains the output-order problem. The [November 18 2026 strong selective direct product paper, §6](https://arxiv.org/html/2609.26678v3) leaves the Boolean MM gap open because the prior distributions depend on the selected set of output indices. The earlier classical general model lower cited in SIAM is weaker. We do not claim first classical TS bound, first standard tiled upper, first switching estimate, or an arithmetic exponent improvement. Searches of arXiv/GitHub and 2025–26 preprints found no matching fully adaptive bound; the 2611.06717 combinatorial arithmetic-time and 2609.40180 Boolean verification results concern other resources/problems. The contribution is a single fixed distribution for all intervals, with the following conditional matching argument.

## 1. Sparse blocks with uniform expansion

The same construction works for the square and rectangular cases. Let h,L be positive integers, 2hL<=k, and let N=hL. There are h row-oriented groups and h column-oriented groups, with inner length L each. Any unused inner positions are zero.

For either orientation let v denote the opposite exterior dimension (l or m). There exists a fixed N by v binary matrix W in which every column has exactly d=floor(c L) ones, with a small absolute c>0, such that for every subset J of e<=min(h,v) columns,

    |union of supports of W[:,J]| >= alpha e L.                   (1)

Here alpha=c/16 suffices, provided L is large enough that d>=cL/2 and d>=C(1+log(2+v/h)) for a suitable absolute C. In particular for the square construction with L=floor(n/(2h)), m=l=k=n and 1<=h<=n/C1 for sufficiently large absolute C1, this condition holds uniformly. Unlike a coarse n^e union bound, it does not require L>=log n in the square case.

Proof. Pick independent uniformly random d-subsets of [N]. For fixed J and t=floor(alpha e L), if t<d failure is impossible. Otherwise the probability that the union lies in one of the t-subsets is at most

    binom(N,t)(binom(t,d)/binom(N,d))^e
      <= (exp(1)N/t)^t (t/N)^(ed).

We have t<=ed/8 and t/N<=alpha e/h. Its logarithm is at most t+(ed-t)log(t/N), hence at most -c2 ed(1+log(h/e)) for an absolute c2>0 (choose c,alpha fixed small). There are at most (exp(1)v/e)^e subsets J, whose logarithmic count is bounded by e(1+log(2+v/h)+log(h/e)). Taking the stated lower bound on d sufficiently large makes the sum over e bounded by a geometric series less than one. Fix the two W matrices before drawing any hidden variables. The square assertion follows from n/h<=2(L+1), since cL/2 dominates 1+log(2+2(L+1)) for every sufficiently large L.

For each row-oriented group let M_A=max(m,L), and define a known partition of [M_A] into L nonempty classes of sizes between M_A/(2L) and 2M_A/L. Draw an independent uniform true permutation pi_g on M_A labels, use only its first m rows. Put A_g[i,t]=1 precisely when pi_g(i) is in class t, and put B_g=W_g, the corresponding length-L block of the fixed N by l matrix. For the column-oriented groups use independent permutations sigma_g on M_B=max(l,L), first l positions, with class membership in B and fixed transpose of the second W in A. The raw blocks are concatenated along the inner dimension. Formula:

    C_ij = OR_g W_g[class(pi_g(i)),j]
             OR OR_g W'_g[class(sigma_g(j)),i].                   (2)

The fixed opposite matrices can be known for free. A hidden query asks membership of one permutation value in a prescribed class of size <=2M/L, where M=M_A or M_B. The distribution is over genuine binary input matrices of the specified shape, with independent permutations across groups and correlated rows within each permutation. It never gives free access to the actual hidden value or inverse.

For each fixed output, the chance of a one is at most 4d/L<=4c, by a union over all columns' nonzero support in the two opposite matrices. Choose c<=1/100. Markov's inequality gives probability >=3/4 that at least ml/2 true output bits are zero.

## 2. Conditional switching and a bounded number of revealed assignments

Consider a fresh algorithm whose starting state is independent of the permutations and that asks q classical entry queries. Fix its independent randomness. The following disclosure is only for the proof, and does not change the actual queries or reveal extra information to the algorithm.

Maintain a partial matching in each permutation's bipartite graph. Initially no assignments are disclosed and every edge is allowed. At each step, conditional on the enlarged history, each undisclosed matching is uniform among perfect matchings of its remaining allowed graph; different groups are independent conditional on this history. A query to a public bit or a disclosed row is determined. A query to an undisclosed row tests the remaining edges for its class, of size <=2M/L. If it hits, record the exact value and remove that row and column. If it misses, delete all surviving edges in the tested class. Repeated queries do not create repeated deletion charges.

Use original size M as the denominator for heavy thresholds. Once a row or column is incident to at least M/8 cumulatively distinct negative edges (including earlier removed endpoints), disclose its assignment or inverse assignment if still undisclosed, and remove the matched pair. Repeat until all remaining deficits are below M/8. If at any time fewer than M/2 rows remain, disclose all of that group's remaining assignments. A group's terminal full disclosure costs at most as many pairs as had already been removed. Every disclosed pair is charged only once. The handling after an answer but before the next query is deterministic given the enlarged history.

These disclosures preserve the stated posterior. Conditional on the fixed seed, the query addresses and answers, the heavy rule, and the disclosed assignments are deterministic. For any compatible residual matchings the exact same enlarged history is produced. Thus the compatible set consists precisely of the fixed assignments and the still-allowed residual permutations, even though the actual algorithm can choose addresses and output coordinates adaptively. No probability conditioning on a selected graph is made before running the algorithm.

We use the following switching inequality. In a bipartite perfect-matching host on M' remaining rows and columns, assume M'>=M/2 and every deficit is at most M/8. For an allowed edge (i,j), each matching containing it can swap the column of row i with that of any other row that preserves both allowed edges. There are at least M'-1-M/8-M/8>=M/4-1 choices; each resulting matching not containing (i,j) has a unique inverse, since its row matched to j determines the transposition. It follows that

    Pr[(i,j) is matched | current graph] <= C3/M.                (3)

The constants hold for all sufficiently large M; in our source M>=L and L is a sufficiently large constant. Therefore an undisclosed-row positive class query occurs with conditional probability <=C4/L. Heavy disclosures are at most C5 q/L deterministically: a negative query deletes <=2M/L edges, each counted at its two endpoints in its own group of size M, hence total normalized negative degree over all groups <=4q/L. Each heavy disclosure charges >=1/8 normalized negative degree to a new endpoint. Complete group disclosure costs at most a factor two in the total matches revealed.

Let H denote the number of disclosed matches after q queries over all groups. If q<=c3 w L, for any w>=1 and any fixed delta>0, choosing c3 small enough gives

    Pr[H>delta w] <= exp(-c4 w).                                 (4)

Indeed the positive discoveries at undisclosed rows are dominated in their upper tail by Bin(q,C4/L), by conditional mgf: the conditional expectation of exp(t I_positive) is <=1+(C4/L)(exp(t)-1); iterate over the query history. Combine the deterministic heavy count and factor two for exhausted groups. Stopping adaptively early is handled by padding with deterministic queries. This proves (4) without assuming independent rows or class tests.

## 3. Exponentially rare correct selected zeros on one fixed source

Fix an outcome of the fresh algorithm, selecting r distinct putative zero output coordinates. As in the quantum proof, consider its bipartite graph. Set w=w(r)=min(r,h sqrt(r)). Delete edges whose two endpoints both have degree >2sqrt(r); there are fewer than r/4 such edges. Orient the rest toward a low-degree endpoint and retain the larger orientation, with at least 3r/8 edges. Trim its per-vertex degree to min(h,degree). The retained edge count e is at least c5 w. No limit on the number of selected vertices is necessary in the classical argument.

If the row orientation is chosen, a true zero for each retained edge imposes that the row group's label avoid a set F_ig of column-support labels in each of h groups. Equation (1) gives

    sum_{i,g}|F_ig|/L >= alpha e >= c6 w.                         (5)

The column orientation is identical. Consider only its selected groups; no condition on the opposite groups is needed. The event that the retained zero claims are true requires these class avoidances. In a group of original size M, let f_i count forbidden values among [M] for each constrained row i. From balanced class sizes, sum_{i,g} f_i/M >= (1/2) sum_{i,g}|F_ig|/L >= c7 w.

Now condition on the full enlarged transcript of §2. The claimed graph and orientation are fixed. If a disclosed row violates its avoidance, the true-zero event is empty. Dropping all constraints on disclosed rows loses at most one unit of normalized forbidden mass per disclosed row. Removing disclosed columns loses at most one unit per removed column, since there were at most M constrained rows. The same holds for a fully disclosed group. Thus on H<=delta w, the sum of residual forbidden counts divided by original M is at least c7 w-2H>=c7 w/2 by choosing delta small.

We need a uniform probability bound in the remaining allowed matching host. First ignore its previously deleted edges and take a uniform permutation on its M'>=M/2 residual labels. Let n_i be each constrained row's count of allowed values after forbidding residual zero-event values, enlarged to at least floor(M'/2). This enlargement loses at most a factor two of each forbidden count (for small sizes adjust the absolute constant). Bregman's permanent inequality gives the event probability at most product over constrained rows of a_{n_i}/a_{M'}, where a_j=(j!)^(1/j). This ratio has a clean bound with no additive Stirling error. In fact

    log a_{j+1}-log a_j = (log(j+1)-log a_j)/(j+1)
                          >= c8/(j+1)

because at least floor(j/2) of the factorial factors are <=j/2, so log a_j<=log j-c8 for j>=2. Summing from n_i to M'-1 gives log(a_{n_i}/a_{M'})<=-c8(M'-n_i)/M'. Thus for the uniform residual permutations, all the necessary zero constraints have probability <=exp(-c9 w).

To restore the actual residual matching hosts, condition each uniform residual permutation on avoidance of its remaining queried-negative edges. The denominator for this conditioning is at least exp(-C6 q/L) over all groups. To see it, delete those edges in any deterministic order from the complete residual host; every intermediate deficit is bounded by the final one (<M/8). Inequality (3) gives probability of each successive avoidance at least 1-C3/M. Multiplying and taking logarithms proves a lower bound exp(-C7 sum_g D_g/M_g), where D_g is the number of residual deleted edges in group g; this sum is <=2q/L even if different groups have different M. Every valid transcript has a nonzero denominator. Division bounds the conditional probability of the necessary zero constraints by exp(-c9 w+C6 q/L). For q<=c3 w L, shrink c3 so this is exp(-c9 w/2). No independence of queried rows is used, and the calculation concerns the actual history, not a resampled source.

Combine with (4) and average the conditional probability over transcripts (and the independent seed). After changing absolute constants and taking w above an absolute threshold,

    q<=c10 L w(r)  =>  Pr(first r distinct zero claims are true)
                          <= exp(-c11 w(r)).                     (6)

The event presumes at least r distinct zero claims; otherwise it is empty. This uniform selective statement permits arbitrary output order and arbitrary adaptive classical computation. It holds for all r on the very same distribution at fixed h,L. In particular, it does not use a union bound over which zero coordinates are chosen.

## 4. Memory and cumulative charging

Use the usual state replacement argument. A randomized algorithm whose interval starts at query boundary a with S_a bits has at most 2^{S_a} possible states there (including control). Guess a uniform independent state, or use the uniform distribution on padded states. The probability of any positive continuation event under its actual correlated state is at most 2^{S_a} times the independent-state event bound. This is domination for each input, and is valid for subnormalized branches of specified state size. Independent randomness can be fixed and averaged. Output history is not available for free. The first r distinct zero claims can be extracted from the external continuation transcript for analysis, with no feedback. Initial independent state needs no replacement.

Assume T polynomial in the dimensions; larger T makes the asserted bounds trivial. For all starts, lengths ell, r and relevant size declarations, union over polynomially many choices. By (6), with probability 1-o(1) every correct interval satisfies

    w(Z) <= C(u_a+ell/L),                  u_a=S_a+C' Lambda,
    Z <= C''[(u_a+ell/L)+(u_a+ell/L)^2/h²].                       (7)

Here Z is the number of zero outputs in the interval. Require the rare threshold to be at least C Lambda so the union is valid. Sizes beyond the possible threshold give a trivial bound without state replacement. Attach writes before the first and after the last query to adjacent intervals consistently. The initial interval uses u_0=C' Lambda regardless of allocated state. There is a run on which (7) holds, the whole answer is correct, and at least ml/2 outputs are zero: the source has probability >=3/4 of many zeros and the success guarantee is >=2/3 on every actual input, so the joint probability is >=1/2 before the o(1) rare union.

Partition that run backwards exactly as follows. At right boundary b choose latest a<b with L u_a<=ell=b-a. For ell>=2,

    sum_{j=a}^{b-1} u_j >= ell(ell-1)/(2L) >= ell²/(4L)

from the failed inequality at every later j. Equation (7) bounds zero emissions by O(ell/L)+O(sum u_j/(h² L)). If no such a exists, the remaining prefix has triangular area at least b²/(2L), and its fresh-state bound adds only O(Lambda+Lambda²/h²) to the same charge. This count includes all emitted zero coordinates once. The sum of actual u_j is at most a constant times the augmented worst-case V, and T_actual<=T. Consequently

    ml <= C12[T/L+V/(h² L)+Lambda+Lambda²/h²].                   (8)

This is the fundamental fixed-h inequality.

For the square case choose h independently of the actual input, outputs, seed and state profile. The compulsory T>=c0 n² follows, for example, by fixing one input to all ones and comparing the all-zero opposite input with each single-bit perturbation. If T>=c1 n³ the bound V>=T already gives T V>=c1² n^6. Otherwise choose h=floor(c2 n³/T), with c2 small and c1 smaller so h>=1 and h≈n³/T; compulsory T>=c0 n² ensures h<=n/C1. L=floor(n/(2h))>=n/(4h) and §1 holds. Take c2 small enough that the first term in (8) costs at most n²/4; additive logarithms are o(n²). It follows that V>=c n² h² L>=c n⁶/T. Peak V<=T(S+C0 log(2n)) gives (A). All constants are absolute. No logarithmic loss in the product T V, even though address/control overhead is included.

For general rectangles the same single-entry perturbation with A or B fixed all ones gives T>=c k(m+l). The proof is by coupling: on the all-zero variable input, a deterministic fixed-seed path that never queries a changed bit is identical to the single-bit perturbed run. The two correct products differ. Bounded-error success on both forces query probability >=1/3 for each respective address, so total expected queries >=one-third the number of entries. Taking the maximum over the two families proves the stated sum up to constants.

Write s=V/T>=C0 Lambda. If k>=C13 Lambda and ml>=C14 Lambda², let H0=floor(k/(C13 Lambda))>=1 and choose h near min(sqrt(s),H0), with integer rounding and constants. Then L=floor(k/(2h))>=C Lambda, so either opposite exterior meets §1, even if sizes are extremely unequal. The additive terms in (8) are absorbed for C14 large. As L≈k/h, we obtain

    T >= c ml k/(h+s/h)
      >= c' ml k/(sqrt(s)+Lambda s/k).

This proves the rectangular lower in (B) up to a logarithm. If ml<C14 Lambda², the extra term in F is itself at most polylogarithmic times compulsory k(m+l).

If k<C13 Lambda, restrict all but one inner coordinate to zero and take independent fair hidden bits on the two exterior vectors. Their Boolean outer product has at least c ml true ones with constant probability. One can use the fixed product distribution with a constant chance of at least m/4 row bits and l/4 column bits equal to one; probability uniformly bounded below also for exterior lengths 1, by the elementary binomial median bound or direct small cases. The input event has probability bounded below; pointwise success at least 2/3 gives a positive joint probability by integration over that event. Any r distinct correct one claims involve >=sqrt(r) distinct row or column bits, all required to be true. From a fresh state, q<=c sqrt(r) queries reveal at most q of those bits. The remainder are independent fair bits conditional on the full classical history, so a selected-outcome event is exponentially rare in sqrt(r). This is uniform in the selected coordinates. Apply the same state replacement and backwards partition using L=1 and capacity O((u_a+ell)^2). It yields V>=c ml (discard O(Lambda²) when ml large, otherwise use compulsory). Therefore T>=c ml/s. Since k<C13 Lambda, the noncompulsory term in F(s) is <=k² ml/s=O(Lambda² ml/s). This handles all shapes and proves (B) without a hidden polynomial-aspect assumption.

## 5. Upper schedules and exact scope

Choose effective mutable memory b>=C Lambda bits, up to harmless constants. One schedule holds a Boolean output tile of side lengths at most sqrt(b), clipped to the two exterior dimensions. For each inner coordinate, query the two corresponding exterior bit strips and OR their outer product into the resident tile. Emit completed outputs and discard. This costs O(k(m+l)+mkl/sqrt(b)) queries and O(b) bits including addresses. Another schedule holds the two full-inner operand panels of exterior widths at most b/k, each clipped to its dimension, and repeatedly computes individual product bits from those resident panels, writing each once. Its query count is O(k(m+l)+ml k²/b), resident O(b). Use this second schedule only if b/k is at least a constant. Otherwise the first is better. The better query count is O(F(b)). No full writable output matrix or rereading emitted entries is assumed.

These schedules are deterministic and work for every input, not just this distribution. Choosing a fixed width b within both memory caps gives augmented V=O(T b), expressing the matched average and peak tradeoffs. At square size n with b=Theta(S+log n) clipped at n² (and feasible address constants), this gives T V=O(n⁶) and the upper in (A). Boolean square computation follows too by the usual block embedding of two inputs into one matrix, with constant blowup, but is not a separate novelty claim.

Run bash replay.sh for the exact finite controls. They exercise enlarged-transcript posterior equality, query switches, multiplicities of class membership, normalization of forbidden-edge deletion, exact Bregman ratio inequalities, graph orientation and losses under removed rows/columns, and resource-window identities. Finite tests supplement the symbolic argument. No measurement of time, hardware, cryptographic application, or unrestricted arithmetic exponent is asserted. The classical proof is a companion to the genuinely output-adaptive quantum lower, not a claim that the quantum intermediate-state upper is solved.
