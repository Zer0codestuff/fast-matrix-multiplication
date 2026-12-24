# Finite matrix stabilization of arbitrary hypergraph tensor sums

24 December 2026. All fields and all fixed finite hypergraphs, with arbitrary positive integer label dimensions and arbitrary finite direct sums. Conditional on the November 24 spectral geometry and exact rectangular rank results and December 22 three-site variance theorem. The new conclusions concern asymptotic tensor rank under external products, not a new ordinary square matrix multiplication exponent.

## 1. Complete stabilization decision and sharp correction

For a fixed nonzero tensor T on k>=2 sites, write M=max_S rank Flat_S(T). Let E_q be an identity matrix of integer size q on TWO NEW sites, and b=log_2 q. Call T finitely stabilizing if its asymptotic rank in the external product T external E_q equals q M for at least one q. Spectral monotonicity in b then gives equality for every larger q.

We give a complete finite stabilization criterion, and the sharp first nonzero asymptotic correction, for every T that is a direct sum of arbitrary weighted hypergraph tensors, including arbitrary overlapping shared labels of unbounded (fixed) arity. Multiple identical supports and singleton labels are allowed; discard singleton labels (local nonzero vectors) and width-one labels. For summand i and old cut S write

    c_i(S) = sum_{e split by S} log_2 d_{i,e},     r_i(S)=2^{c_i(S)}.

Here each label d has a shared diagonal tensor, supported on its own arbitrary subset of sites, and the summand is the grouped product of those independent labels. For a nonempty proper cut the direct sum has flattening rank sum_i r_i(S). Assume at least one positive label on >=2 sites; otherwise T is a diagonal tensor of size m (#summands) and is already stabilizing. Thus

    M=max_S sum_i r_i(S)>m,

where we may use the empty/full cuts with r_i=1 as surrogate profiles; they are not optimal. The actual empty/full flattening rank of T is 1.

A critical partition is an ordered disjoint partition (P,F,C) of all old sites, with P,C nonempty, F possibly empty, such that c(P)=c(C) componentwise and sum_i r_i(P)=M. There is always one, with F empty. For a critical partition define h_i as the total weight of labels that meet P and F, and do not meet C. It equals the corresponding weight meeting C,F but not P, since the two cut profiles are equal. Put

    pi_i=r_i(P)/M,        H_* = max_critical sum_i pi_i h_i.               (1)

Then for every sufficiently large integer q,

    log_2 Rtilde(T external E_q)
       = b + log_2 M + H_*^2/(4b) + O_T(b^{-2}).                          (2)

More strongly, there is a finite K depending only on the fixed input such that for every sufficiently large b>K the excess is bounded above by H_*^2/[4(b-K)].

**Complete exact dichotomy:** if H_*=0, T stabilizes exactly for all sufficiently large q. If H_*>0, its asymptotic rank strictly exceeds q M for EVERY finite q, including q=1. The decision uses just integer products over cuts and checking whether a one-sided shared label of width >1 exists at a critical partition. The leading coefficient is explicitly computable from those products and positive logarithms. This is a finite characterization; it does not assert efficient computation in the number of sites.

This extends arbitrary graph direct sums: for shared labels containing >=3 sites, nested equal maximal cut profiles are not by themselves an obstruction. The balanced label mass h_i, not merely the cut poset, is the correct obstruction. For example, take all six unit-weight pair labels of a K4 and add a single genuine five-site shared label involving those four sites and a fifth. There is no cut splitting all labels, and nested maximizing subsets occur by moving the fifth site. Nevertheless every critical partition has h_i=0, and exact finite stabilization holds. Graph-only direct sums admit the stronger exact eventual formula in [GRAPH.md](GRAPH.md); (2) is only the sharp first-order correction for hypergraphs in general.

## 2. Spectral geometry and two trimming inequalities

We invoke normalized compatible spectral spaces from OpenAI's November 24 Euclidean geometry preprint (fixed revision 3344da5):
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026
and the terminology/extension results in Zhou, Asymptotic Spectral Geometry and the Complexity of Tensors, https://arxiv.org/abs/2611.38525v3, §§2–4.
For a fixed spectral point on the full sites, common-label scale is one; H_S denotes log price in that full scale, and d(x,y) is the binary wire price. Joint geodesic convexity, transport of one leg by a dimension-sized wire, intersecting set submodularity of shared-label price nu(·), compatibility under insertion/deletion of sites, and Strassen maximization are used below.

The strengthened input is Yan and Gan, A three-group formula for the universal asymptotic rank exponent of tensors, December 22, https://hexagonmath.org/pdf/2612.05934v1, Theorem 2.2 (three-site variance), and Appendix A for the price rules. Fix the two new matrix sites A,B with D=d(A,B)=1-delta. For every old site X there exists y_t on their geodesic at fraction t in [0,1] with

    h^2:=d(X,y_t)^2 <=4(1-D^2)t(1-t)<=8 delta t(1-t).                   (3)

Proof: let p_a,p_b,p_x>0 sum to one, c=p_a+p_b, t=p_b/c. CAT(0) squared convexity and minimization of two weighted squares give

    min_z sum p_j d(X_j,z)^2 /(4p_ap_bp_x)
      >= D^2/(4c p_x)+d(X,y_t)^2/[4c t(1-t)].

By the cited variance theorem the left infimum is at most the squared three-site price, at most 1. Take a sequence approaching the infimum, use 4c p_x<=1, and compactness of the geodesic segment. This includes degenerate limiting t.

For 0<=u<=t<=v<=1 let s=u+1-v, so d_c=d(y_u,y_v)=D(1-s). Two bounds valid in the actual CAT(0) spectral space (no global flat or orthogonal projection assumption) are

    nu({y_u,y_v,X}) - d_c <= delta + 4 sqrt(delta s),                    (4)
    d(y_u,X)+d(y_v,X) <= d_c+sqrt(delta)+delta+8 sqrt(delta s)
                                             if delta<=1/4.             (5)

Indeed f(u,v)=nu({y_u,y_v,X})-D(v-u) is separately geodesically convex. Its four rectangle corners (u,v)=(0,1),(t,1),(0,t),(t,t) are bounded above respectively by delta,h,h,h. The latter three follow by a wire tree and monotonicity (duplicates free). Bilinear convex interpolation at alpha=u/t and beta=(1-v)/(1-t) bounds f by delta+(alpha+beta)h. At t=0 or 1 use continuity or h=0 directly. Inequality (3) gives alpha h<=sqrt(8 delta u) and beta h<=sqrt(8 delta(1-v)); Cauchy yields (4).

For distances, d(y_u,X)<=(1-alpha)d(A,X)+alpha h, and d(A,X)>=Dt-h. Hence d(y_u,X)<=d(A,X)-Du+2alpha h; the analogous right inequality gives d(y_v,X)<=d(B,X)-D(1-v)+2beta h. The exact all-field rectangular matrix multiplication theorem in OpenAI November 24 (same fixed repository revision, and the exact rectangular formulation) gives for every a>=h_0>0 the spectral inequality

    a D+h_0[d(A,X)+d(B,X)] <= a+h_0+h_0^2/(4a).

It is the graph-triangle exponent with edge weights (a,h_0,h_0). The price normalization for these three sites is <=1; continuity allows real weights. Minimize the resulting upper bound for the distance sum at a/h_0=1/(2sqrt(delta))>=1, using a limit for delta=0. This gives d(A,X)+d(B,X)<=1+sqrt(delta) and proves (5).

For any collection of middle sites with t in [u,v], apply (4) and intersecting submodularity over the common endpoints to obtain

    nu({y_u,y_v} union middle) <= d_c+k(delta+4sqrt(delta s)).          (6)

The same inequality holds for any subset of the middle sites together with the endpoints. This is the key strengthened trimming estimate.

## 3. Cut-profile concentration and the exact hypergraph core structure

Write F(z)=log_2 sum_i 2^{z_i}; c(S) is a vector in [0,W]^m for fixed W, and the maximum over its finite family is log M. If z is any convex combination of profiles with mass mu(c) on each distinct profile, then there exists a constant gamma>0 depending only on the finite family such that

    F(z)<=log M-gamma s_all,
    s_all=1-max_{c*: F(c*)=log M}mu(c*).                                (7)

To see this, let g>0 be the gap from log M to the largest nonmaximal profile value. The nonmaximal mass s0 incurs Jensen loss at least g s0. On the quotient by constant-coordinate vectors, F is uniformly strongly convex on this bounded box. In detail the Hessian is ln 2 times diag(lambda)-lambda lambda^T, lambda_i=2^{z_i}/sum 2^{z_j}; on the zero-sum subspace its quadratic form is >=(ln 2)2^{-W}/m times squared norm. Distinct maximal profiles cannot differ by a constant vector, and their projected pairwise distances have a positive minimum d_*. If s0>=s_all/2 use g. Otherwise the maximal profiles have total mass >=1/2, and the ordered sum of products of weights on DISTINCT maximal pairs is >=(1/2)(s_all-s0)>=s_all/4. The strong-convex Jensen deficit is at least kappa d_*^2 s_all/16, with kappa=(ln 2)2^{-W}/m, by the pairwise variance identity. This proves (7); if a single maximal profile exists use the nonmaximal gap directly. There is a nonmaximal profile by M>m.

Now consider any critical partition (P,F,C). For any U subset of F write V=F minus U. For every summand i,

    c_i(P union U)+c_i(P union V) >= c_i(P)+c_i(C)=2c_i(P).             (8)

Check label by label. If a positive label meets both P,C, it is cut in both. If it meets exactly one of P,C and some F, it is cut in at least one, in both if its F part meets both U,V. A label wholly in F contributes twice if it crosses U,V. All others contribute zero. Both rank sums on the left cuts are <=M. Componentwise exponential convexity and (8) imply that their average is >=M; equality forces both cut profiles to be exactly c(P), for EVERY U. In particular NO positive label wholly inside F with at least two sites is possible, and NO positive one-sided label can meet two distinct F sites: choose U splitting them to violate equality. Moreover the P-only and C-only incident weights at each individual middle vertex agree, say h_{i,x}, by taking U={x}. Their sum is h_i.

Thus grouping P and C into endpoint sites, retaining each F site separately, and removing local internal labels produces the following LITERAL tensor core: labels meeting BOTH endpoints, optionally with middle sites, of total weight z_i^*=c_i(P)-h_i, and balanced graph stars with one wire of aggregate weight h_{i,x} from each endpoint to x. All labels removed from P/C are local vectors, and multiple identical copies of a label at a grouped site identify with one. This exact coordinate normalization does not require independent projections chosen for different cuts. Each compressed endpoint bank has actual dimension r_i(P). The structural claim uses the aggregate direct-sum rank optimum, not maximization in each component separately.

## 4. Sharp upper and lower bounds

Fix a full normalized spectral character. Let P_i denote the price of old summand i. If the actual old subsystem has common-label scale rho<=1, the direct-sum price is rho log_2 sum_i 2^{P_i/rho}, bounded above by F(P_i). The latter inequality follows from monotonicity in rho (entropy derivative nonnegative). If rho=0 all prices vanish, and the same upper holds. Thus J=bD+F(P_i) upper-bounds the actual full price.

Project each old site to one y_{t_j} from (3). Sort the fractions, including ties. Let z be the average of c(S) over threshold cuts S={j:t_j<r}, r in [0,1]. For any fixed coefficient tensor, an exact tensor-train factorization along this order has consecutive bond ranks given by the actual prefix flattening ranks. Successive factorizations by full-column-rank bases give the next rank unchanged, by injectivity. Place its local factors at y_{t_j}; wire costs give price <=D z_i. Then transport old local legs back to x_j. Since all local dimensions fixed, (3) implies

    P_i <= D z_i + O_T(sqrt(delta)) <= z_i + O_T(sqrt(delta)).          (9)

No equality of tensor price on a line is needed. By the flattening lower bound, contenders can be restricted to actual prices >=b+log M. Combining (7),(9),

    b delta + gamma s_all <= O_T(sqrt(delta)).

Consequently as b grows, delta=O_T(b^{-2}), s_all=O_T(b^{-1}). In particular delta<=1/4 and the largest maximal profile c* has strictly positive threshold measure.

Let P be the first threshold cut with profile c*, and C the complementary shore of the last such threshold cut (both nonempty). Set u=max_{j in P}t_j and v=min_{j in C}t_j. The middle F=complement(P union C) has t_j strictly between u,v. By (8) ALL cuts between these extremes have the same maximum profile, so it occupies one uninterrupted interval [u,v] up to zero-measure ties. Thus s_all=u+1-v=s, and (P,F,C) is critical. This is where the label incidence structure eliminates possible interior gaps.

We now use the exact tensor-train factors on the two tails only. Compress the grouped P and C support via full-column bases, leaving the central tensor on the two boundary banks and F. For a hypergraph this central core is just the label tensor described in §3 up to injective changes of basis on the two boundary banks, hence identical in price. To verify the bond ranks along the tails, a smaller prefix S within P has the same rank for the P-basis tensor viewed with its boundary bank as for the original summand: the complementary middle map on that boundary bank injects because the core is full rank there. The same holds for suffix C. Thus the tail prices with cores at y_u,y_v are at most

    D [ integral_0^u c_i(S(r)) dr + integral_v^1 c_i(S(r)) dr ].

The physical tail legs are transported to their projected sites, at cost O_T(sqrt(delta s)), since min(t_j,1-t_j)<=s on both tails. The central label price at the compressed endpoints and actual middle sites is bounded using (6) for the labels covering both endpoints, and (5) for each pair of balanced star wires of weight h_{i,x}. Its total is

    D(1-s)c_i^* + h_i sqrt(delta) + O_T(delta+sqrt(delta s)).

Combining, P_i<=D z_i+h_i sqrt(delta)+O_T(delta+sqrt(delta s)). The constants are uniform because all data and possible core partitions are finite. Use D z_i<=z_i. A Taylor estimate for F at z has uniformly bounded Hessian. Its gradient differs from pi=gradient F(c*) by O_T(s), since ||z-c*||_infty<=Ws. Therefore

    F(P_i) <= F(z)+ (sum_i pi_i h_i)sqrt(delta)
                        + O_T(delta+sqrt(delta s))
             <= log M -gamma s+H_*sqrt(delta)
                        +O_T(delta+sqrt(delta s)).

Absorb the mixed term by maximizing C sqrt(delta s)-gamma s <=C^2 delta/(4gamma). With a fixed K this gives

    J <= b+log M + H_*sqrt(delta)-(b-K)delta
      <= b+log M + H_*^2/[4(b-K)].                                     (10)

The argument only needed contenders, and all other characters satisfy the lower baseline already. Strassen maximization proves the upper. If H_*=0, it is EXACT once b>K and the preceding finite threshold conditions hold.

For the converse and the sharp leading coefficient, choose a critical partition realizing H_*>0. Its F is nonempty. Group all F onto a single site, group P,C into the two other sites and put the two external E_q legs there respectively. For component i the triangle has weights A_i+b,h_i,h_i, where A_i is the total original weight meeting P and C but NOT F. The remaining labels meeting P,C,F are triple diagonals of weight Z_i; c_i^*=A_i+Z_i+h_i.

For 0<t<=1 the exact rectangular triangle exponent supplies a common normalized spectral point on three sites with

    d(P,C)=1-t^2/4,       d(P,F)+d(C,F)=1+t/2.

Indeed take weight ratio h/a=t, a>=h>0, in the sharp exponent a+h+h^2/(4a). Compact spectral maximization and differentiability in both a,h imply these price derivatives at the maximizer. The same character evaluates ALL summands; a three-site diagonal has normalized price one. Grouping and compression are restrictions for rank. We obtain the exact lower bound on log excess

    log_2 sum_i pi_i 2^{ h_i t/2 - A_i t^2/4 } - b t^2/4.              (11)

Its derivative at t=0 is H_*/2>0 (continuous limit), so it is positive for some t>0 for EVERY finite b>=0. For b sufficiently large take t=H_*/b and use Jensen, obtaining >=H_*^2/(4b)- (sum_i pi_i A_i)H_*^2/(4b^2). Together with (10) this proves (2). All widths are actual integers, so there is no rounding in the definition of the critical profiles.

## 5. More general arbitrary-coefficient reduction

The following local-to-global finite stabilization equivalence does not assume hypergraph or graph structure. Let T=direct sum of arbitrary nonzero fixed tensors T_i over the same old k sites. Use c_i(S)=log actual component flattening rank. For each critical partition P,F,C with equal maximal profiles as above, group old P and C into two sites, retain F separate, and compress the two grouped banks in EACH summand to their actual supports. Let K_{P,C} be the direct sum of those compressed tensor cores. Necessarily its maximum flattening rank is M: the outer grouped cut attains M, and all cuts are grouped restrictions of T. Then

    T finitely stabilizes  iff every K_{P,C} finitely stabilizes.        (12)

Necessity follows by grouping and restriction with the same external matrix. When F empty a core is a matrix and already has rank M. The equivalence can be tautological on a tensor already possessing two maximizing singleton legs and cannot be advertised as an algorithm deciding arbitrary tensor stabilization. But it localizes the obstruction to equal-profile nested maximal cores, reduces orders whenever either grouped shore has >=2 sites, and generalizes the antichain criterion to arbitrary direct sums. In particular if maximum cut profiles never repeat along a strict nested chain, T stabilizes exactly. For a single tensor the core condition is automatically met if each critical middle tensor has asymptotic rank M after grouping the boundary shores but keeping middle legs separate. For general direct sums the core criterion concerns the actual sum, not its individual rates.

Proof of sufficiency. Use the same geometry, (7),(9), and near-contender bounds as above. Pick c* with maximal mass and the first and last threshold cuts with that profile, forming P,F,C and u,v,s=u+1-v. Without hypergraph structure, s can now be STRICTLY SMALLER than s_all: interior nonmaximal profiles are permitted. Thus define z' by replacing ALL threshold profiles between u,v by c*, leaving tails unchanged. Then ||z'-c*||_infty<=Ws, and (7) gives F(z')<=log M-gamma s, because s is exactly the mass of other profiles on the two tails and for large b the c* mass is >1/2. Also s<=s_all=O_T(sqrt(delta)).

Write p_i for the actual price of core component i at y_u,y_v and x_F, and let d_c=D(v-u). The core common-label scale rho_c satisfies d_c<=rho_c<=d_c+k(delta+4sqrt(delta s)) by (6). In particular rho_c>0 for sufficiently large b. All finitely many critical cores in the hypothesis have a common finite stabilizing parameter b0, by monotonicity. Insert the external E_{2^b0} at duplicated core endpoint sites (choose integer q0 and b0=log_2 q0). Normalizing the core spectral evaluation by rho_c gives

    F(p_i/rho_c) <= log M + b0(1-d_c/rho_c).

The supporting tangent of F at c* therefore yields

    sum_i pi_i (p_i-d_c c_i^*) <= (b0+sum_i pi_i c_i^*)(rho_c-d_c)
                               = O_T(delta+sqrt(delta s)).             (13)

To use Taylor at z', control the entire residual e_i=p_i-d_c c_i^*, not just its pi-weighted mean. By the core's tensor train along projected middle sites its price is <=D integral_u^v c_i(S(r)) dr+O_T(sqrt(delta)). The core cut ranks on intermediate cuts equal those of original T_i by the two injective boundary maps. Since interior non-c* profiles have total measure <=s_all=O_T(sqrt(delta)), we obtain e_i<=O_T(sqrt(delta)). Also e_i is bounded below by a fixed -W since every nonzero tensor has nonnegative price. As in §4 the actual full summand price is bounded by

    P_i <= D z'_i + e_i+O_T(sqrt(delta s)).

For near-contenders, this upper price vector must have F >=log M (since bD<=b). The baseline F(D z')<=log M. The upper bounds e_i<=C sqrt(delta) imply that each e_i is also >=-C' sqrt(delta): along the straight segment of bounded vectors from D z' to D z'+e, every partial derivative of F has a fixed positive lower bound, and positive contributions from all other components are O(sqrt(delta)); include the uniform transport O(sqrt(delta s)). The case delta=0 follows by the same inequality directly. Hence ||e||_infty=O_T(sqrt(delta)). Taylor expanding F(D z'+e) at D z' costs O_T(delta), and its gradient differs from pi by O_T(s+delta). Apply (13), and bound the extra transport and the gradient error by O_T(delta+sqrt(delta s)). We conclude

    F(P_i) <= log M-gamma s+O_T(delta+sqrt(delta s)) <= log M+K' delta.

Therefore all contenders have actual total price <=b+log M once b>=K'. This proves (12), also when F empty (the core scale is simply the endpoint distance). If all summands have rank-one across every cut, T is a size-m diagonal by local maps, as before. No separate conjecture about arbitrary T_i arithmetic or semialgebraicity is made.

## 6. Comparators and reproducibility

Liu, A uniform exponent bound for asymptotic tensor rank, https://hexagonmath.org/pdf/2611.00972v1 Theorem 5.1 proves the limit of Rtilde/(q M) is 1. Tomar, Euclidean prices for tensors and graphs, https://hexagonmath.org/pdf/2612.00226v8 §7.7 Prop.7.11 and Remark 7.12 give a sharp general O((log M)^2/log q) log error up to order-dependent constants, not the finite exact dichotomy or the leading coefficient. Wang–Cao–Li–Gao [Theorem 34 and Corollary 35](https://arxiv.org/html/2611.37796v1), Winters [Hexagon:2612.03636v1](https://hexagonmath.org/2612.03636v1), and Grenfell [Theorem 1.1 and rigidity (1.5)](https://hexagonmath.org/pdf/2612.03430v2) (v2, Dec 24) already give leading and eventual exact formulas at dominant edges of single graphs (with the stated respective assumptions), not general hypergraph direct sums. The primary Zhou 2611.38525v3 has hypergraph cut flattenings, shadow graph comparisons, enumeration rank vs two-colorability, and three-group lower bounds (§§2,5); these do not decide finite external stabilization for shared-label sums. The Dec22 Yan–Gan paper proves sharp worst-format rank and supplies (3), not this input-specific external rank asymptotic. Fresh arXiv, GitHub and Hexagon searches Dec24 before work and the same-term gate afterward found no complete finite stabilization criterion or sharp coefficient for arbitrary hypergraph direct sums. The result is conditional on the recently cited spectral/rectangular inputs; it is not an unconditional resolution of arbitrary tensor rank. All finite combinatorial and trimming scalar steps are independent of further graph rigidity assumptions.

The included verifier enumerates exact integral hypergraph cut profiles, checks the critical core structural equalities for all middle assignments, the trimming scalar inequalities, the sharp correction ledger and examples. No floating-point approximations of asymptotic rank, hardware measurements, or claims of numerical speed. Reproduce with bash replay.sh.
