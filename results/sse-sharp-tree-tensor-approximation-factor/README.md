# The sharp tree-tensor relative Frobenius approximation factor under Small-Set Expansion

28 December 2026. **Conditional theorem resolving the approximation-factor barrier side of Simons workshop Problem 6.1.** For every fixed number m>=3 of network nodes and every constant gamma>0, assuming the standard Small-Set Expansion Hypothesis (SSEH) and P≠NP, there is no polynomial-time algorithm for all explicit real tensors and all prescribed ranks in the m-node tree-network class with squared relative Frobenius approximation guarantee m−1−gamma. The hard tree is a star with m−1 leaves; the central tensor itself carries one unconstrained physical index, as allowed in the precise problem definition. All edge ranks are equal. Hard inputs are binary, nonnegative tensors with entirely flat leaf unfolding singular spectra. The same lower bound holds for strictly positive integer input. Consequently the general known squared-error factor m−1 is optimal **as a worst-case uniform approximation ratio**, conditionally on SSEH. In particular no o(m) approximation guarantee is possible even for ordinary Tucker format (one additional untruncated tag leaf). This is not a claim for path-only tensor trains, algorithms permitting rank inflation, or a pointwise strict improvement with supremum still m−1. The complexity hypothesis is not proved here. The usual randomized guarantee is ruled out assuming SSEH and NP not contained in BPP.

**Primary prior gate.** [Amsel et al., 2602.05394v3 §6.1, Problem 6.1](https://arxiv.org/html/2602.05394v3#S6.SS1) explicitly asks to improve the m−1 squared factor or prove its optimality under computational assumptions, with o(m) especially desirable. Their definition permits any node to carry at most one physical mode; each leaf carries one, and the star's central node has at least two children. [Fahrbach–Ghadiri 2508.06693](https://arxiv.org/abs/2508.06693) proves tight examples for specific HOSVD, sequential HOSVD and HOOI algorithms, not hardness for every polynomial-time algorithm. [Ghadiri–Fahrbach–Fu–Mirrokni 2302.03886](https://arxiv.org/abs/2302.03886) treats the core-shape packing problem with varying rank budget. [Mahankali–Woodruff–Zhang 2207.07417 / ITCS24](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2024.79) gives fixed-parameter, near-linear and bicriteria algorithms, and fine-grained rank-one inverse-accuracy hardness (Theorem 4, Appendix E); their near-optimal bicriteria rank bounds do not respect the present fixed ranks. The original SSE hypothesis is [Raghavendra–Steurer STOC10, Problem 1 and Conjecture 1.3](https://www.dsteurer.org/paper/expansion.pdf), also [Raghavendra–Steurer–Tulsiani 1011.2586, introduction](https://www.dsteurer.org/paper/ssereductions.pdf). The exact regular edge-weighted formulation used below is stated in [Manurangsi 1705.03581, Definition 1 and Conjecture 2](https://arxiv.org/pdf/1705.03581). The use of random walks in SSE gap amplification is classical (e.g. [Raghavendra–Schramm APPROX14](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.381)); we do not claim new SSE hardness or walk concentration. The new mechanism is orthogonally tagged walks that make the full continuous multilinear approximation objective a discrete union-of-hits objective, and the exact near-m lower gap. Direct current arXiv/GitHub/2025–26 searches for tensor-approximation factor hardness, Tucker SSE reduction and this explicit Problem 6.1 found no equal-scope work. This is a bounded novelty check.

## 1. Standard hypothesis and a polynomial labelled regular walk

Use the standard regular edge-weighted SSE promise. For every fixed eta0>0 there is a fixed delta in (0,1/2] such that distinguishing the following cases for a regular undirected graph on N vertices is NP-hard. The normalized transition matrix P is symmetric, entrywise nonnegative and stochastic, and k=delta N is the prescribed integer set size:
- YES: some k-set S has normalized exit probability phi(S)=1−(1/k)sum_(u,v in S) P_uv <= eta0.
- NO: every k-set S has phi(S)>=1−eta0.

All weights have their usual finite rational input representation. In the unweighted case P is the regular random-walk matrix. The stationary measure is uniform pi(v)=1/N. The exact-size formulation above is sufficient; no stronger interval-of-sizes conjecture is used. Because delta is fixed, instances with k<2 (or bounded N) can be decided by brute force and ignored for hardness.

For convenience obtain EXACT uniform labelled path samples even for arbitrary rational edge weights. Given any fixed analysis tolerance eta>0 and original eta0=eta/2, choose the integer D=ceil(2N/eta). For u≠v set R_uv=floor(D P_uv)/D and set R_uu=1−sum_(v≠u) R_uv. This is an actual symmetric nonnegative stochastic matrix whose row is the uniform distribution on D labelled successor slots. For every S and u in S the exit mass decreases by at most N/D<=eta/2. Thus the original YES remains phi_R(S)<=eta, and every original NO k-set satisfies phi_R(S)>=1−eta. No assertion about SSE hardness for unweighted simple graphs is necessary. We use loops and parallel labelled slots only in the reduction, not as the input hardness assumption.

Let ell=m−1. With uniform initial vertex and ell−1 independent uniform slot choices, the walk (w_1,...,w_ell) has the transition matrix R and uniform marginals. There are exactly W=N D^(ell−1) labelled walks; repeated vertex sequences with different slots are distinct labelled walks. Since ell and eta are fixed constants, enumerating all W walks costs polynomial time in the original bit input length. The explicit tensors below have N^ell W entries, also polynomial for each fixed ell; there is no claim of efficient reduction uniformly linear in ell. This suffices to rule out arbitrary fixed-factor improvement at every fixed m, and hence any o(m) guarantee for a single all-network polynomial-time algorithm.

## 2. A sharp union gap from the SAME standard SSE promise

Write <f,g>_pi=(1/N)sum_v f(v)g(v), and use real indicators. The transition R is a self-adjoint contraction in this inner product (symmetry and Jensen on each stochastic row). For arbitrary k-sets S_1,...,S_ell define the loss event U={some w_i belongs to S_i}.

YES. Choose all S_i equal to the YES set S. For a first visit after time 1 there is an incoming transition from outside S. Stationarity and symmetry imply Pr(w_i outside S,w_(i+1) in S)=delta phi_R(S)<=delta eta. The elementary union bound gives
    Pr(U) <= delta [1+(ell−1)eta].                          (1)

NO. For every k-set T, <1_T,R1_T>_pi<=eta delta. For two k-sets S,T use B=S union T, of size b between k and 2k. Choose a uniformly random k-subset C of B. For any distinct u,v in B their probability of inclusion is k(k−1)/(b(b−1))>=1/6 for k>=2; for u=v it is k/b>=1/2. Nonnegativity of R implies
    <1_B,R1_B>_pi / 6 <= E<1_C,R1_C>_pi <= eta delta.
Thus for all S,T,
    <1_S,R1_T>_pi <= 6 eta delta.                            (2)
In particular no assumption on expansion of sets of size 2k is needed.

For a fixed k-set S, p=R1_S has 0<=p<=1 and total stationary mass delta. Take T to be the indices of its top k entries. By (2), its mass on T is <=6 eta delta. Every p_v outside T is at most 6 eta since all k entries of T are at least p_v. Consequently
    ||R1_S||_(2,pi)^2 <= sum_(v in T) p_v/N
                          +6 eta sum_(v outside T) p_v/N
                       <=12 eta delta.                     (3)
For every lag a>=2, self-adjointness, contraction, and Cauchy–Schwarz give
    <1_S,R^a 1_T>_pi
      = <R1_S,R^(a−2)R1_T>_pi <=12 eta delta.                (4)
No laziness or spectral positivity is required; even a bipartite graph is allowed. At lag 1 (2) is stronger, and all pairwise hit probabilities are <=12 eta delta. The first two terms of inclusion-exclusion now yield for EVERY collection of k-sets
    Pr(U) >= ell delta − 12 eta delta binom(ell,2)
           = ell delta [1−6(ell−1)eta].                    (5)

The YES upper/lower-NO ratio is therefore at least
    G_ell(eta)=ell [1−6(ell−1)eta]/[1+(ell−1)eta].
Its deficit from ell is 7ell(ell−1)eta/[1+(ell−1)eta]. For any fixed 0<gamma<ell−1 take a positive rational eta<=gamma/(16ell²), so G_ell(eta)>ell−gamma/2. The trivial gamma>=ell−1 endpoints follow from arbitrarily smaller positive gamma. The parameters eta and delta remain constants in the complexity reduction.

## 3. Exact continuous-to-discrete objective, with no restriction on factor matrices

Construct the actual tensor in (R^N)^{otimes ell} tensor R^W
    A = sum_(labelled walks w) e_(w_1) tensor ... tensor e_(w_ell) tensor e_tag(w).
Every path has its own orthogonal tag coordinate. The tensor is binary, has exactly W nonzero entries, and ||A||_F²=W. The network has ell leaf nodes, each carrying one walk-vertex physical index, attached to a central tensor node carrying the tag physical index (one index at every node). Each edge has prescribed rank r=N−k. This is permitted by the network definition of Simons Problem 6.1: ell=m−1>=2, the center has ell children, and the number of nodes equals the number of physical modes. All contractions along the ell edges involve arbitrary real factors, not coordinate subspaces.

With any fixed leaf factor spaces V_i, the feasible physical tensor subspace is
    V_1 tensor ... tensor V_ell tensor R^W.
Every tensor in it is realizable by choosing the central core appropriately, and every network tensor with these spaces lies in it. The exact best core is the orthogonal projection (Q_1 tensor ... tensor Q_ell tensor I)A, where Q_i projects onto V_i. We may enlarge dimensions to exactly r without worsening the error. Conversely every rank-r orthogonal projector comes from a legal leaf factor bank. Write d_(i,v)=<e_v,Q_i e_v>. Then d_i belongs to the hypersimplex {0<=d_v<=1, sum_v d_v=r}; this is literal, whether or not Q_i is a coordinate projector.

Because the distinct tags remain perfectly orthogonal under the projection, ordinary Pythagoras and tensor-product squared norms give
    ||(Q_1 tensor ... tensor Q_ell tensor I)A||_F²
      = sum_w product_(i=1)^ell d_(i,w_i).                 (6)
All non-diagonal entries of the leaf projectors disappear from the exact objective. The maximum of the right side over all such diagonal vectors is attained by vectors with zero-one entries: for each i separately it is a linear function on the hypersimplex, maximized by choosing the r largest coefficient positions. Replace one coordinate vector at a time; each replacement is nondecreasing. All zero-one vectors of this kind ARE diagonals of legal coordinate projectors. Hence relaxing to the entire hypersimplex did not change the maximum, and arbitrary non-coordinate real or complex factors cannot beat it. Equivalently, maximizing over the compact product of Grassmannians and then performing these replacements gives a genuine coordinate optimum.

Let S_i be the k omitted positions. We have proved the EXACT identity
    OPT(A)/W = min_(|S_i|=k) Pr[ some w_i in S_i ],         (7)
where OPT is the minimum squared Frobenius error over all represented tensors, not just HOSVD, coordinate selection, orthogonal core methods or any algorithm. In particular OPT>=delta W>=1 by the single-mode marginal. Every constrained leaf unfolding actually has Gram equal to D^(ell−1) I_N: different rows are orthogonal because every tag labels a unique input tuple, and by uniform marginals exactly W/N entries occur in each row. Thus all these singular values are equal.

For an algorithm guaranteed output squared loss at most (ell−gamma)OPT, (1) and (7) imply on YES that its actual loss is at most (ell−gamma) W delta [1+(ell−1)eta]. On NO every legal tensor, irrespective of how computed, has loss at least W ell delta [1−6(ell−1)eta], strictly higher by (5) and the chosen eta. Both separation thresholds are explicit rational numbers with polynomial bit lengths. The output's squared Frobenius loss can be evaluated on the dense explicit tensor or from its factors, in polynomial time for fixed ell and ordinary polynomial-length numerical representations. A standard polynomial-time (bit/Turing) approximation algorithm would decide the original SSE promise. A randomized success probability at least 2/3 gives the corresponding BPP consequence. We do not infer Turing hardness for unrestricted unit-cost real machines with arbitrary uncomputable constants.

The previously known (ell=m−1) worst-case upper bound applies to this whole network class. Since gamma may be arbitrarily small at each fixed ell, the standard uniform approximation ratio is conditionally optimal. Even the ordinary Tucker star with the tag as an extra fully untruncated leaf has ell active rank constraints and ell+2 network nodes, with precisely the same hard objective. This latter format alone rules out o(m) and any constant factor independent of tensor order. No hardness is claimed for a chain alone.

## 4. Strictly positive integer inputs

Let L=N^ell W be the number of scalar entries and J the all-ones tensor of that shape. For the same fixed gamma choose integer M>=100 ell L/gamma and form Apos=M A+J. Its entries are positive integers equal to 1 or M+1, with polynomial bit length. The legal network set is a cone under multiplication by positive scalars, and distance to a nonempty set is 1-Lipschitz. Thus
    |dist(Apos/M,S)−dist(A,S)| <= sqrt(L)/M <= gamma/(100ell).
Since dist(A,S)>=1 from (7), the distances in the two cases change by relative factor at most t=gamma/(100ell). Squared loss ratios between the NO lower and YES upper thresholds therefore decrease by at most factor ((1−t)/(1+t))² >=1−4t. The previous ratio exceeds ell−gamma/2, and the new ratio exceeds ell−gamma/2−4t ell > ell−gamma. The thresholds can be chosen rational by using the squared conservative factors (1−t)² and (1+t)² and the factor M². This gives the same hardness for strictly positive data, without any random-noise or perturbation conjecture.

## Exact support and limitations

The verifier enumerates literal labelled walk banks on regular and symmetric-weighted examples, all small coordinate subset profiles, actual rational non-coordinate projectors and physical projected tensor slices, flat leaf unfoldings, all singleton/pair/union counts, row-rounding, top-set inequality and rational gap margins. It verifies the continuous objective reduction using actual tensor-product contractions. Finite tests are not a proof of SSEH, and we do not claim that SSEH itself is resolved. No ordinary matrix-multiplication exponent, hardware performance, or HSS result is asserted.
