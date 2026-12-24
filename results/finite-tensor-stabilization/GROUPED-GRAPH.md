# Complete eventual rank law under arbitrary bipartite graph amplification

24 December 2026. Extension of [GRAPH.md](GRAPH.md) (BASE). This extends both its spectral and arithmetic result to grouped amplification on the physical old legs, and external amplification by an arbitrary bipartite graph on disjoint new legs. All named late-2026 dependencies in BASE persist; the Schanuel input is required only for the arithmetic corollary. No assertion for nonbipartite heavy graphs, partial overlap of external/old legs, arbitrary coefficient tensors, finite rank, or measured hardware performance.

## 1. Statement

On k>=2 labeled old vertices take T=direct sum of nonzero graph tensors T_i, weights w_{i,e}=log_2(integer q_{i,e}), m summands. Let H be a nonempty finite bipartite graph with positive integer edge weights ell_e and total L_H=sum ell_e. Write H(q) for its ordinary graph tensor whose e-th wire dimension is q^{ell_e}, q>=1 an integer. Consider either:

(A) H has its vertices among the old k legs (pad other legs by units), and S_q=T grouped-Kronecker H(q), i.e. the ordinary same-leg graph amplification;

(B) the vertices of H are entirely new/disjoint from the old legs, and S_q=T external H(q).

In each case take cuts of the union vertex set; call them compatible if they split EVERY edge of H. Define c_i(S)=sum of w_{i,e} over crossing OLD edges, c(S)=(c_i)_i and r_i(S)=2^{c_i(S)}. Let

    M_H=max_{S compatible} sum_i r_i(S).

In (A) compatibility guarantees a nontrivial cut of old legs, and the maximum flattening among compatible cuts of S_q is q^{L_H} M_H. In (B) an old maximizing nontrivial cut can always be extended compatibly to H; thus M_H equals BASE's M and the same flattening lower holds. Handle if all old edges zero directly: T is diagonal on k>=2 legs, rank of either amplification is q^{L_H} m by the product upper and a compatible flattening lower (for B split old legs nontrivially). Thereafter leave vertices isolated in both graphs unconstrained or assign to fixed shores as needed.

Call P,F,C critical if their disjoint union is the full vertex set, every heavy edge joins P to C (none meet F), and old-cut profiles c(P)=c(C) both attain M_H. Put

    a_i=w_i(P,C),  h_i=w_i(P,F)=w_i(F,C),
    pi_i=2^{a_i+h_i}/M_H,     b=log_2 q.

For every sufficiently large q the EXACT asymptotic rank is

    log_2 Rtilde(S_q) = b L_H+log_2 M_H+
        max_{critical P,F,C; 0<=t<=1}
        [ log_2 sum_i pi_i 2^{h_i t/2 - a_i t^2/4}
                       - b L_H t^2/4 ].                            (1)

For this class the formula shows eventual equivalence of external bipartite amplification to one external rank-q^{L_H} matrix; [EXTERNAL.md](EXTERNAL.md) proves the stronger all-q identity for arbitrary old tensors. Grouped amplification can restrict the maximizing cut profiles radically; (1) gives a complete finite weighted nonlinear reduction even for many shared heavy edges and high original order. This extends Grenfell's SINGLE weighted graph dominant-edge theorem by a simultaneous nonlinear direct sum.

Exact finite stabilization at q^{L_H} M_H iff there are no two strictly nested compatible maximizing cuts S subset U with identical full old component vectors and with a difference containing a vertex incident to at least one old or heavy positive edge. Such nested difference necessarily contains ONLY heavy-isolated vertices: an edge with both endpoints flipped would be uncut both before and after (difference vertices originally all on the same shore); an edge with exactly one endpoint flipped cannot be cut both times. If nested with an active difference, the usual grouping proof gives some h_i>0; otherwise its active internal old edge may be split by an extra compatible cut, increasing M_H, contradiction. Conversely a critical partition with any h_i>0 gives such a nested pair. Therefore in the nonstabilizing case rank is strictly >q^{L_H} M_H for EVERY finite q, including the small-q regime: the contact lower derivative at zero is positive. Write H_* for the maximum critical sum_i pi_i h_i. The leading log excess for nonstabilizers is exactly

    H_*^2/(4 L_H log_2 q) + O((log q)^(-2)).

For the conditional arithmetic classification, replace BASE's b by L_H b throughout. The eventual winning profile is a unique consolidated weighted multiset of pairs (A_i,H_i)=(2^{a_i},2^{h_i}) computable under Schanuel by the same analytic germ test. If positive and heterogeneous, all sufficiently large q have transcendental rank. If positive and homogeneous (A,H0), H0=s^v0 with primitive integer s>1, the rank is algebraic iff A q^{L_H}=s^v for an integer v>=1. This is either an eventual geometric progression of integers (possibly empty) or none: all primes of A and q must divide s, and v must solve L_H divisibility of v e_p(s)-e_p(A) simultaneously; solutions are a residue class mod L_H since gcd_p e_p(s)=1 (or empty), with nonnegativity deciding the starting point. For one compatible maximizing cut profile with no obstruction, rank is eventually integer and no Schanuel is needed.

## 2. Modified projection estimates, actual versus surrogate

Normalize a full spectral evaluation to one. Define P_i(x) as the old weighted graph distance score. In A the actual log price is EXACTLY

    J_b(x) = b sum_{heavy e} ell_e d(x_u,x_v) + F(P(x)),
    F(v)=log_2 sum_i 2^{v_i},

by full-subsystem additivity. In B it is <=J_b by the old shared-price argument in BASE §1, even if some old sites coincide. In both cases the compatible cut lower gives max J_b>=b L_H+log_2 M_H.

Let W0=max_i sum_e w_i, C0=max(1,W0+log m-log M_H), ell_min=min_e ell_e, and E=number of heavy edges. At a maximizer,

    sum_e ell_e (1-d_e) <= C0/b,
    delta0=C0/(b ell_min),
    1-d_e <= delta0 for each heavy e.

For large b delta0<=1. Choose ANY heavy edge as anchor segment, distance D>=1-delta0. Apply BASE §1's endpoint-sensitive height estimate to ALL vertices, including other heavy vertices. Obtain y_j on the segment at fraction t_j, with height <=sqrt(2 delta0). For each heavy edge,

    |t_u-t_v| >= D|t_u-t_v|
               >= d(x_u,x_v)-2 sqrt(2 delta0)
               >= 1-delta0-2 sqrt(2 delta0)
               >= 1-4 sqrt(delta0).

Hence under parallel threshold cuts S_s={j:t_j<s}, the measure of thresholds not splitting all heavy edges is at most 4 E sqrt(delta0) by the union bound. Take b large enough this is <=1/2, for example b>=64 E^2 C0/ell_min. Let z' be the conditional mean of old-cut profile vectors over the GOOD thresholds splitting every heavy edge, and z their unrestricted mean. Then ||z-z'||_infty <=4 W0 E sqrt(delta0), since all coordinates are in [0,W0]. BASE §1's two-sided graph transport gives ||P-z||_infty <=4 W0 sqrt(delta0), so

    ||P-z'||_infty <= K sqrt(delta0),
    K=4 W0 (1+E).

Since F(P)>=log M_H and F is 1-Lipschitz in infinity norm, F(z')>=log M_H-K sqrt(delta0), while F(z')<=log M_H by convexity over COMPATIBLE profiles only.

## 3. Uniform tangent cut gap and exact rigidity

Repeat BASE §2 with the finite set of distinct COMPATIBLE cut vectors and M_H. If nonmaximal compatible vectors exist use gap g=log M_H-max nonmax F>0; otherwise g=1 (there is no nonmax mass). If more than one maximum profile, use kappa=(ln 2)2^{-2W0}/m and projected separation D_*^2 as in BASE; gamma=min(g/2,kappa D_*^2/8), or gamma=g/2 for unique max. The same quantitative Jensen bound applies to z'; the max-profile mass >=1-K sqrt(delta0)/gamma. As before

    ||P-c*||_infty <= K sqrt(delta0)(1+W0/gamma)

for some maximizing compatible profile c*. Define eta=min positive tangent gap lambda(c*) dot(c*-v) over every distinct compatible v and max c*, positive by strict logsumexp convexity modulo constants. If there are no distinct pairs, use eta=1 (all profiles identical, no competitor). It suffices that

    b >= (C0/ell_min) [4 W0 K (1+W0/gamma)/eta]^2.

Then lambda(P) differs little enough from lambda(c*) to give all other compatible cut profiles a weighted gap >=eta/2, while identical profiles are tied. A compatible max cut of the full tangent graph maximizes its old weights within compatible cuts. Any incompatible cut loses at least b ell_min heavy weight and gains no more than W0 old weight; for b ell_min>=W0+eta/2 every full maximizing cut is compatible, and all incompatible cuts lose >=eta/2.

At the J_b maximum its gradient full graph has the old edges weighted by sum_i lambda_i(P)w_{i,e}, plus all heavy edge weights b ell_e (combine overlaps). Convex tangent support argument identical to BASE §3. The missing maximum cut weight beta is in [0,W0]. If beta>0, the positive gap capped at beta satisfies g'>=min(beta,eta/2). Its total weight >=b L_H. Add the sufficient bounds b ell_min>W0 and

    b L_H >= 2 W0+eta+max(W0,2 W0^2/eta)+8192 W0.

Then Grenfell Dec24 2612.03430v2 Theorem 1.1 condition (1.2) applies, giving EXACT rigidity of every maximizing distance table of this aggregated weighted graph on its positive-degree vertices. ALL heavy-active vertices are fixed on a shore: flipping a single such vertex in a compatible cut violates at least one heavy edge, and no maximum cut is incompatible. The free-set vertices are thus heavy-isolated, and every heavy edge crosses the opposite fixed shores. Write P,C for these shores and F for the free set. Both cuts assigning F all to either shore are compatible full maximizing cuts and hence have identical old max profile c*. This identifies a critical partition. The rigid metric expresses the heavy-edge common distance as 1-t^2/4 and the sum of the two third-site distances as 1+t/2; t<=1 under the stated heavy threshold (beta<=W0, max weighted cut >=b L_H). Substitution into J_b gives exactly the candidate in (1). If beta=0 use an optimal cut and the convex tangent inequality to attain J_b=b L_H+log M_H.

For the reverse inequality, any critical P,F,C with some h_i>0 admits a common VVW contact spectral point as in BASE: group the legs into three positions. All heavy edges simply add the dimension q^{L_H} to the P–C wire of every triangle. In A grouping a direct sum gives a direct sum of the three-block graph tensors; in B the same holds whenever all three groups contain an OLD vertex, because all old block labels are represented in every grouped position and the heavy factors tensor each block identically. If one of the three groups lacks old vertices in B, a critical partition with h_i>0 for at least one i is impossible: if F lacks old vertices then h_i=0, or if P/C lacks old vertices one of the equal h_i sides is zero. Such a candidate has maximum at t=0 and is covered by the compatible flattening q^{L_H} M_H. In A likewise h_i>0 ensures all three groups contain relevant old vertices, and the zero case uses flattening. Local internal edge vectors removed independently per old direct-sum block. The ordinary grouped triangle spectral values yield (1); every positive critical candidate is a legitimate lower for all q by the common actual contact point. This proves the theorem without assuming general graph L3 exactness at arbitrary weights.

## 4. Prior/comparison and reproduction

Prior gates Dec24 searched arXiv/GitHub/Hexagon stabilization, grouped amplification, dominant edges, graph direct sums, including latest Grenfell v2 (single weighted graph), Tomar v8 and Liu external matrix limit; see BASE §6. No equal-scope nonlinear direct-sum exact amplification for arbitrary bipartite heavy supports located. This uses all of BASE's named recent geometric inputs, not an independent proof of them. The algebraic corollary repeats BASE §5 without new number-theory assumptions. The finite exact verifier checks compatible cut nested/critical characterization, bad-threshold union and profile conditioning ledgers. These are proof controls, not finite-rank or timing experiments.
