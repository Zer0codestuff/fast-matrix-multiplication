# Sharp high-confidence width laws for one and two rounds of Walsh subspace embedding

26 December 2026. **Exact-real randomized numerical linear algebra, actual standard sign/Walsh/subsample law.** We answer the high-confidence extension of Workshop Problem 5.6 / TR-01, rather than re-proving its already solved constant-failure statement.

Let n be a power of two, F its normalized real Walsh matrix, D_j independent diagonal fair signs, and J an independent uniform k-element coordinate subset (without replacement). For a fixed n-by-r isometry U, consider

    X_1=F D_1 U,       X_2=F D_2 F D_1 U,
    G_j=(n/k) X_j^T S_J S_J^T X_j.

The desired event is ||G_j-I_r||<=epsilon. Let L=1+ln(1/delta), for sufficiently small absolute delta>0 and 0<epsilon<=a small absolute constant. (Bounds in the fixed-success regime follow also from credited ordinary results.) Define a **worst-ambient prescribed width** K_j(r,epsilon,delta) as the smallest uniform width budget, meaning the literal choice k=min(n,ceil(K_j)) must work for every power-of-two n>=r and every fixed isometry U of that rank. Width lower bounds here exhibit some bad ambient n, not a bad instance at EVERY large ambient n. Full sampling is always exact.

**Single round, all ranks:**

    K_1(r,epsilon,delta) = Theta( (r+L)(L+ln(2r))/epsilon² ).     (A)

**Two rounds, high-confidence regime r<=L (including a single vector):**

    K_2(r,epsilon,delta) = Theta( L/epsilon² + L²/epsilon ).       (B)

The upper in (B) is for every n, with the cap by n, and holds for any k at least the displayed budget whenever k<n. The new lower L²/epsilon holds already for a single fixed vector at an ambient power of two n=Theta(L²/epsilon) when epsilon L>=1. In that case even sampling up to half those coordinates can fail more frequently than delta. It is not a claim for every n>>L²/epsilon. In the complementary accuracy regime the classical distributional JL lower supplies L/epsilon². Thus the usual Gaussian prescribed width does **not** extend from constant success to arbitrarily high confidence for the standard two-round law. At fixed small epsilon its worst-ambient width is quadratic in log(1/delta). At epsilon<=1/L it does regain the optimal distributional JL order. Both widths are actual coordinate counts, not assertion on hardware or arithmetic MM exponents.

**Any number of rounds:** [LAYERS.md](LAYERS.md) proves the necessary width $K_t\ge c[L/\varepsilon^2+(L/t)^2]$ for every $t\ge1$ and $r\le L$. Thus no fixed number of rounds reaches the Gaussian high-confidence width at fixed distortion. Even rank one requires $t=\Omega(\sqrt L)$ rounds to attain $O(L)$ width uniformly in the ambient dimension. Sufficiency of growing rounds is not asserted.

For r>L the single-round upper (A) also applies to the double law, since one can condition on the earlier orthogonal transform. Independently, the large-rank moment theorem of Yang below provides the sharp Gaussian order r/epsilon² when r is large enough relative to (L+log r)^1000; this is a credited conditional-to-that-theorem extension of its parameter choice. We make NO general sharp claim in the intervening rank-confidence regime. The new rank-one and r<=L result is unconditional and does not rely on Yang's trace analysis.

## 0. Primary comparison and scope

Fresh direct 2025–26 arXiv/GitHub gate before work: [Simons Workshop 2602.05394v3, Problem5.6](https://arxiv.org/html/2602.05394v3) and [TR-01, Open Problems in Numerical Linear Algebra](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/randomized-and-low-rank-approximation/TR-01). Yuning Yang, [Subspace embeddings with the rerandomized SRHT, arXiv:2609.13946v1](https://arxiv.org/html/2609.13946v1), Theorem1, September 12 2026, already answers TR-01 affirmatively at prescribed width min(n,C r/epsilon²) and failure .01. It uses centered-projection trace moments, with Proposition3 rank condition r>=2(4p+1)^1000 and small-rank second moment Lemma12. The earlier theorem therefore does not assert an extrapolation to logarithmic failure uniformly for small ranks. We explicitly credit it and do not claim to resolve the already solved constant-failure question again. The new results are the high-confidence laws (A),(B), and their genuine difference from the Gaussian benchmark.

Joel Tropp, [Improved analysis of the SRHT, 1011.1595](https://arxiv.org/abs/1011.1595), Theorem3.1 & §3.3, gives the usual log-n flattening/bounded-row analysis and coupon-collector rank obstruction; we credit the latter and sharpen the parameters with actual count tails and a rare one-vector event. The recent Martínez Aguilar–Grigori [Block leverage score homogenizers, arXiv:2612.18422v1](https://arxiv.org/html/2612.18422v1), December 11 (sections 3–5), gives Gaussian-order embedding dimensions for different block-structured homogenizers paired with a sparse random sketch, including block Hadamard and modified Kac constructions; it does not concern the exact one- or two-round global Walsh transform followed by a uniform coordinate subset studied here. The current [NLA-lib SRHT theorem](https://nla-lib.org/explore/statements/bd3fc175-221b-5b2e-8e81-4a6eb1299f06/) likewise lists the n-dependent flattening upper. [Kane–Meka–Nelson, Almost Optimal Explicit Johnson–Lindenstrauss Families, Theorem3](https://people.eecs.berkeley.edu/~minilek/publications/papers/derand_jl.pdf), directly checked, proves exp(-C(k epsilon²+1)) worst-vector failure for k<n/2 in *any* linear-oblivious distribution; [Nelson–Nguyen 1308.3280](https://arxiv.org/abs/1308.3280) is the general OSE lower. Those baseline lower bounds are credited, not new.

We use only standard scalar Hoeffding, [Tropp matrix Bernstein 1004.4389, Theorem 1.4](https://arxiv.org/abs/1004.4389), and the classical convex Euclidean-Lipschitz concentration on the independent sign cube, a corollary of [Talagrand, Concentration of measure and isoperimetric inequalities in product spaces (1995)](https://www.numdam.org/item/PMIHES_1995__81__73_0/). The latter states Pr(f>median(f)+t)<=4exp(-c t²/Lip²) for convex real f of independent ±1 coordinates; no stochastic process new theorem. The fixed-size/Bernoulli monotone coupling is the same elementary device as Yang Lemma11. We state all applications explicitly. No use of arbitrary sparse embedding or randomized sign matrix builders other than the two actual independent Walsh sign layers. Targeted high-confidence/rerandomized SRHT, rare alignment and n-free truncation primary arXiv/GitHub 2025–26 searches found no equal-scope width frontier; negative searching is not proof of absence. The proof is standalone apart from these classical probability inequalities and credited JL lower, not reliant on Yang's high-moment claim.

## 1. A fixed-size truncated sampling principle

Conditional on all transform signs, write A_i=n x_i x_i^T for the row x_i^T of X, a positive rank-one matrix (zero allowed). The population mean is n^-1 sum_i A_i=I exactly since X^T X=I. Write z_i=tr A_i=||A_i||, and cap by removing matrices above a cutoff B: C_i=A_i 1_{z_i<=B}. Define

    mu=n^-1 sum_i C_i,    V=||n^-1 sum_i A_i²||,
    b=n^-1 sum_{z_i>B} z_i.

Then 0<=mu<=I and ||mu-I||<=b; also ||n^-1 sum_i C_i²||<=V. The following elementary statement will be used twice. If b<=epsilon/32, on the population event with specified B,V, and k>=C (V+B epsilon)(L+ln(2r))/epsilon² as well as k>=C L/epsilon², then uniform size-k sampling of C satisfies ||k^-1 sum_{J} C_i-I||<=epsilon except with probability at most delta/8, for a sufficiently large choice of constants and L=1+ln(1/delta). Here any population event may depend on transform signs but not the sample. In addition, the actual untruncated sample coincides with it on J whenever no removed entry is sampled.

For proof use Bernoulli selectors of mean theta=kap/n, kap=(1±epsilon/8)k. For densities <=1, conditional independence gives the matrix sum

    kap^-1 sum_i xi_i C_i − mu
       = kap^-1 sum_i (xi_i-theta) C_i.

Summands norm<=B/kap and summed expected squares norm<=V/kap. Tropp Bernstein in both signs and threshold epsilon/8 gives failure <=2r exp[-c kap epsilon²/(V+B epsilon)]. The count |J_B| has the binomial law and has Chernoff deviation past k with failure <=exp(-c epsilon² k). To transfer to a uniform *fixed* k-element sample, take a uniform permutation, independently generate the binomial count (not the selectors themselves), and use the initial count entries; it has exactly the independent Bernoulli selector distribution. Couple separately to the lower count and upper count via the same fixed-size marginal. On count success for the lower Bernoulli set it is contained in the size-k set; on upper it contains the size-k set. PSD monotonicity and the literal ratios kap/k=1±epsilon/8 compare the normalized sums. If the upper density would exceed one, deterministic k^-1 sum_{J}C_i <=(n/k) I <=(1+epsilon/8)I substitutes. The comparison errors and b margin fit strictly within epsilon. Each use of Chernoff and Bernstein is uniform conditional on the fixed population; union gives the assertion. This proof includes sampling without replacement directly and is valid even if the exact population is very large.

For scalar populations r=1, use A_i=Z_i as nonnegative scalars and V=n^-1 sum Z_i².

## 2. One-round n-free upper, also arbitrary-r double-round fallback

Condition on any earlier independent orthogonal transform (none for the single round). Thus at the last randomization the input is a fixed isometry U'. Every row sqrt(n) x_i is a Rademacher sum of the rows of U' with fixed Walsh signs. For any fixed unit a, its dot product has subgaussian tails by cosh(lambda t)<=exp(lambda²t²/2) and ||U'a||=1. A real 1/2-net of the unit sphere of R^r with <=5^r elements implies

    Pr(z_i > C0(r+t))<=2e^-t,             t>=0.                (1)

The conclusion is uniform over the row and U', so it holds unconditionally. Integrate this tail to bound for j=1,2 and B>=C r

    E[z_i^j 1_{z_i>B}] <= C_j (B+1)^j exp(-c B+C'r).          (2)

Use a first, hypothetical cutoff B0=C_1(r+L) (not the actual output truncation). Choose large C_1 so that the mean of n^-1 sum z_i² 1_{z_i>B0} is <=(r+L) delta/32 by (2). Markov gives, except on probability delta/32, that this latter trace tail is at most r+L. For this same population,

    n^-1 sum A_i² = n^-1 sum z_i A_i
        <= B0 I + (n^-1 sum_{z_i>B0} z_i²) I,
    V <= C(r+L).                                             (3)

This is the missing n-free variance bound: use the exact mean identity rather than require the maximum of n rows to be small.

For actual truncation use B=C_2(r+L+ln(2k)+ln(2/epsilon)). By (2) we have E b<=epsilon delta/1024, hence b<=epsilon/32 except on probability delta/32. By (1) and the uniform sample marginal, probability that ANY of the k sampled rows exceeds B is <= k sup_i Pr(z_i>B)<=delta/32. This last union is over only the actually sampled coordinates, not n, and uses no independence assumption on their transform values. Apply §1 conditional on (3) and b. Take

    k=min(n,ceil(C_3 (r+L)(L+ln(2r))/epsilon²)).

When k=n, exact. Otherwise epsilon B<=C(r+L) because ln k=O(ln C_3+ln(r+L)+ln(2/epsilon)) and epsilon ln(2/epsilon) bounded; choose C_3 large enough to absorb its logarithm as well as all previous constants. The width meets the sampler's Bernstein and count inequalities. Summing sign and sample failures yields <=delta. Every k above the threshold and <n also works: epsilon ln k can enter B but k dominates that logarithm (k/ln(2k) increasing beyond constants), or use the same algebra with k as a larger parameter. Thus (A) upper holds with no hidden log n, for every ambient n and r, and is also a fallback theorem for a second sign/Walsh round. Standard bounded-row SRHT proofs union over n; our two cutoffs use population second moment and only sampled rows.

## 3. Two-round scalar upper: improved quartic population variance

For fixed unit vector v, let u=F D1 v, x=F D2 u; Z_i=n x_i². The first independent sign layer gives, by subgaussian fixed coordinates and union over n,

    ||u||_infty <= sqrt(C(L+ln(2n))/n)                         (4)

except on probability delta/32. Here a log n appears only in the Lipschitz bound below, which vanishes with large ambient dimension, rather than in the required width.

Conditional on fixed u, consider the convex function of the *second* sign vector eta

    f(eta)=n^(1/4) ||F diag(u) eta||_4.

Its Euclidean Lipschitz constant is at most ||u||_infty^(1/2): for any z, the row norm of F diag(u) is exactly 1/sqrt(n), its Euclidean operator norm is ||u||_infty, and

    ||F diag(u) z||_4² <= ||F diag(u) z||_infty ||F diag(u) z||_2
                        <= n^(-1/2)||u||_infty ||z||_2².

For independent fair signs the elementary fourth moment gives E f(eta)^4 = n sum_i E x_i^4 <=3. Thus any median can be bounded by an absolute constant (Markov suffices). Apply the classical Talagrand convex-Lipschitz sign-cube inequality to this *norm of a linear map*, conditional on u, with deviation C sqrt(L) ||u||_infty^(1/2); this yields except with probability delta/32

    V = n^-1 sum_i Z_i² = n ||x||_4^4 = f(eta)^4
      <= C [1+L² ||u||_infty²]
      <= C [1+L² (L+ln(2n))/n] .                            (5)

The last step uses (4). This sharper population variance is the essential use of a second independent sign layer. We do not merely claim its individual coordinates are Gaussian; their dependencies need not be controlled.

Use the same actual cutoff B=C(L+ln(2k)+ln(2/epsilon)), with r=1 and marginal subgaussian last-layer coordinates as in (1). Thus b and probability of removed sampled entries have the same guards. For the width define K=L/epsilon²+L²/epsilon and k=min(n,ceil(C_3 K)). If k=n exact. Otherwise n>=C_3 K. The variance term of §1 at r=1 is bounded by

    L V /epsilon² <= C [L/epsilon²+L³ (L+ln(2n))/(n epsilon²)].

For n>=K, the function (L+ln(2n))/n decreases (L>=1). At n=K the second term is at most C K, since K epsilon=L(1/epsilon+L) and

    L (L+ln(2K)) <= C (L+1/epsilon)^2.

All these inequalities include arbitrarily small epsilon; no unpriced log n remains. Also B L/epsilon<=C K at k of order K, since ln k <=C(ln(2L)+ln(2/epsilon)+ln C_3) and ln(2/epsilon)<=C/epsilon. Enlarge C_3 to absorb constants. Thus the sampler lemma's required width is met, and union yields failure <=delta. The argument works at any larger k<n as well, using monotonic comparison of (L+ln(2k)+ln(2/epsilon))/k. This is the upper (B) at rank1.

For every fixed rank r<=L, take a 1/4-net of the unit sphere in R^r of size <=9^r. Scalar distortion epsilon/2 at per-vector failure delta/9^r yields uniform Gram error <=epsilon by the usual symmetric quadratic-form net inequality ||M||<=2 max_net |a^T M a|. New logarithmic parameter L'=L+r ln9 is O(L). Use the same threshold with enlarged absolute constant, independent of n; full sampling if necessary. Thus (B) upper extends to every r<=L.

Complementary large-r conditional corollary from Yang's Proposition3 and deterministic Lemma2: take p=ceil(C (L+ln(2r))) and suppose r>=2(4p+1)^1000. Their explicitly displayed probability for Bernoulli sampling is <=(K_0^p+2r)(4r/(kap eta²))^p. Choose kap>=C r/epsilon² with eta=epsilon/4; this probability <=delta/8. Count Chernoff then gives uniform fixed k=min(n,C r/epsilon²), as in their Lemma11. This is a cited high-moment corollary conditional on their proof, not used in (A),(B) or their lower bounds. No sharp claim between this extreme large-r regime and r<=L.

## 4. A lower binomial tail tool

We use a simple uniform lower bound for X~Bin(k,p), 0<p<=1/2, 0<epsilon<=1/8, mu=kp:

    Pr(X<(1-epsilon)mu) >= c exp[-C(epsilon² mu+1)].          (6)

For mu below a sufficiently large absolute constant, use X=0 with probability (1-p)^k>=e^-2mu. Otherwise let a=max(3epsilon,6/sqrt(mu))<=1/2 (raise the fixed small-mu threshold). Under the tilted law Q=Bin(k,p(1-a)), the event |X-mu(1-a)|<=2sqrt(mu) has probability at least 3/4 by Chebyshev and lies strictly below (1-epsilon)mu. The log likelihood ratio P/Q at X=mu(1-a) is -k D(p(1-a)||p)>=-C mu a². The entropy estimate follows directly from ln(1+x)<=x or the second-derivative bound with p'≥p/2 and p≤1/2. Its slope as a function of X is ln((1-p+pa)/((1-a)(1-p)))<=C a. Throughout the event the ratio is therefore at least exp[-C(mu a²+a sqrt(mu))]>=exp[-C'(epsilon²mu+1)]. This proves (6) even for a nonintegral mean. There is NO prefactor 1/k that would invalidate tiny epsilon.

A uniform ordered draw with replacement can be coupled to an ordered draw without replacement of k coordinates with TV <=k(k-1)/(2n) (on distinct draws the ordered tuple is uniform; otherwise couple to a fresh distinct tuple). When constructing lower witnesses in freely chosen large ambient n we can make this loss smaller than e^-2L for all k in the tested budget by taking n a sufficiently large power-of-two multiple of the relevant subgroup size. No limit in n is taken inside a probability for a given input.

## 5. Matching one-round lower, all ranks

Rare one-vector event: take s a power of two between c_s L/2 and c_s L (for L beyond a fixed absolute threshold), use ambient coordinate group H x K where |H|=s. Fix v uniform with entry 1/sqrt(s) on H x {0}, zero otherwise. The first signs are all + on this fixed support with probability 2^-s >=exp(-L/16), choosing c_s small. On this event the Walsh transform is exactly uniform on the annihilator {0} x K of size n/s, zero elsewhere. Therefore its sampled squared norm equals (s/k) times the number of hits in the annihilator. With replacement that number is Bin(k,1/s), and (6) gives conditional failure >=exp(-L/8) for all k <=c s L/epsilon², for small fixed c and sufficiently large L. Take n large to make coupling loss negligible. Combined failure >delta. This gives Omega(L²/epsilon²), extend the fixed vector to any rank-r subspace in the chosen n>=r.

Rank and confidence count event (credit the classical subgroup/coupon-collector construction): take r0 the largest power of two <=r, and for r0>=2 use the coordinate subspace H x {0} with |H|=r0. First diagonal signs preserve this subspace exactly on every draw. On that coordinate frame the Walsh row patterns are the r0 mutually orthogonal normalized characters, each repeated n/r0 times. Gram eigenvalues are exactly (r0/k) times the r0 bucket counts in uniform coordinate sampling, regardless of first signs. In the with-replacement model these counts are multinomial with equal probabilities 1/r0. If L>=ln r0, (6) on a SINGLE bucket implies failure >exp(-L/4) for k<=c r0(L+ln r0)/epsilon². If L<ln r0, assume the same width cap with small c. Each undercount event then has probability >=c' r0^-1/4 via (6). The number of such events has variance <=mean: for distinct buckets i,j, conditional on C_i=x the other count is Bin(k-x,1/(r0-1)), so other undercount probability increases in x, whereas the first undercount indicator decreases. Their covariance is <=0 by the independent-copy formula for covariance of two oppositely monotone functions of one scalar. Thus by second moment, probability of any undercount is at least E N/(1+E N), at least 1/2 in this large-r0 regime. Choosing n sufficiently large transfers via the above coupling (including the case of exact full rank r by extending this smaller subspace). This gives Omega(r(L+ln(2r))/epsilon²), with the r0=1/small r and bounded L cases covered by the scalar or ordinary JL lower. The maximum of the two lower bounds is of the order (A). For r>=L the cross term L ln r is absorbed by r ln r; for r<L it is absorbed by L². This proves matching all-rank worst-ambient width for the single round. For fixed small constant failure, this recovers the classical log r obstruction and extends it to accuracy and failure explicitly; no novelty claim for the classical rank-only coupon example.

## 6. Matching two-round lower in the high-confidence regime

The universal one-vector distributional JL bound of Kane–Meka–Nelson Theorem3 already forces Omega(L/epsilon²) at sufficiently large n, extending any bad vector to rank-r. To prove the second term when epsilon L>=1 (otherwise it is dominated by that first term), use an explicit fixed vector on a smaller ambient dimension.

Choose powers of two s in [c_s L/2,c_s L] and m in [c_m L/(2epsilon),c_m L/epsilon], and n=s m; constants c_s,c_m sufficiently small fixed. For sufficiently large L and epsilon L>=1, m>=4, m epsilon>=2, n=Theta(L²/epsilon)>=r for r<=L. Fix exactly the same vector v uniform on H x {0}, |H|=s, and require first signs + on that support (probability 2^-s>=e^-L/16). Thus u=F D1 v uniform on the annihilator {0} x K of size m. Conditional on this event the second signs eta_a on its support are iid fair. For output index (h,b), h∈H,b∈K, the actual entry is

    x_(h,b)= (1/sqrt(n m)) sum_{a∈K} eta_a (-1)^(<a,b>).

Every output bucket b has s identical entries. The fixed bucket b=0 has exact total squared energy

    E0 = (sum_a eta_a)^2/m² .                                (7)

This differs from one-round coupon collector: we do not require second-layer signs all aligned. Let the number of positive second signs be exactly j=ceil(m(1/2+sqrt(epsilon))). Then E0>=4epsilon, and for epsilon<=1/64 and L large the fraction q=j/m stays in [1/2,3/4]. By the elementary binomial type lower

    Pr(Bin(m,1/2)=j) >= (m+1)^(-1) exp[-m D(q||1/2)] .

Indeed under Bin(m,q) the value j=mq is a mode and has mass at least 1/(m+1), and the likelihood ratio is exactly exp(-mD). Since q-1/2<=sqrt(epsilon)+1/m, D<=C epsilon for m>=1/sqrt(epsilon), so this event has probability >=exp(-C epsilon m-ln(m+1)) >=exp(-L/8) by choosing c_m small then universal L sufficiently large. We used epsilon L>=1 so m<=C L², ensuring ln(m+1)=O(ln L), not a cost proportional to ln(1/epsilon) beyond L. All choices of group sizes and input are fixed before the signs.

Conditional on the two sign events (E0>=4epsilon), sample k<=n/2 coordinates without replacement. Probability of AVOIDING ALL s coordinates of b=0 is exactly

    product_{i=0}^{k-1} (1-s/(n-i))
        >= (1-2/m)^k >= exp(-4k/m) >=exp(-2s) .             (8)

(Adjust trivial m=4 constants if needed; large L avoids it.) Choose c_s so this probability >=exp(-L/8). Conditional on this avoidance and the signs, the sample is uniform in the other n-s positions. Its estimated norm squared Zhat=(n/k) sum_{sample}|x_i|² is nonnegative, with exact conditional mean

    E Zhat = [n/(n-s)](1-E0)
            <= (1-4epsilon)/(1-1/m)
            <= 1-3epsilon,                                  (9)

because 1/m<=epsilon. Markov at 1-epsilon gives Pr(Zhat<1-epsilon)>=2epsilon. This argument places NO variance or independence assumption on the remaining output coordinates. Consequently total failure is at least

    exp(-L/16-L/8-L/8) * 2epsilon > delta

for sufficiently large L, using epsilon>=1/L and L=1+ln(1/delta). Every k<=n/2 fails the desired guarantee on this fixed rank-one vector. The actual ambient n is proportional to L²/epsilon, so the worst-ambient budget is Omega(L²/epsilon) in this regime. Extend v to any r<=L. Combined with the universal JL lower from the preceding paragraph, this proves matching (B). For bounded L, the two expressions are within fixed constants of the usual fixed-success scale and the credited baseline covers it; the new term is significant precisely when epsilon L grows.

The proof above applies to the original uniform exact k-coordinate sample, not a Bernoulli approximation or an adaptive sample. It uses moderate second-sign bias, not astronomically rare all-sign alignment on m>>L coordinates. In particular at fixed epsilon and target confidence 1-exp(-L), n=Theta(L²) suffices for a failure even at constant sample fraction; at very large n the bound is not asserted. This is consistent with Yang's constant-failure theorem, and does not exclude other fast sketches, a growing number of randomized rounds or separately repeated-and-aggregated estimators. The separate [all-round lower bound](LAYERS.md) excludes every fixed number of rounds at fixed distortion.

## 7. Exact reproduction and limits

Standard-library exact rational controls check literal integer Walsh transforms with normalization tracked exactly, row leverage population mean, matrix truncation variance guard, first and second subgroup support/repetition/DC energies, fixed-size hypergeometric avoidance and mean after avoidance, multinomial Gram equality and negative covariance, and explicit parameter budget comparisons. Probability inequalities remain analytical and are not validated by small finite experiments. No GPU speed, finite IEEE guarantee, new arithmetic omega, or proof of the intervening all-r two-round regime. All original prior work credited.
