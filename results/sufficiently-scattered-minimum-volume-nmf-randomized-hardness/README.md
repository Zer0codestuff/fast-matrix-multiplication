# Sufficient scattering does not make minimum-volume NMF tractable: a constant-gap promise reduction

**Theorem (December 28, 2026).** There is a deterministic polynomial-time reduction from the promise problem of distinguishing an unsatisfiable 3-CNF from one with exactly one satisfying assignment to the rational-input minimum-volume factorization decision under the exact sufficiently scattered condition (SSC). It outputs X of rank r, with a square latent basis (m=r), a rational threshold τ, and a promised SSC factorization X=W H, H≥0, 1^T H=1^T. In the unique-SAT case the optimum det(W^T W) is exactly τ; in the unsatisfiable case it is strictly greater than (3/2)τ. The promise holds on BOTH cases, with no supplied factorization. The hidden minimizing factor satisfies even the stronger dual-boundary-contact SSC and an expanded p-SSC with p²=r−1−1/[1000(r−1)^3]. The instance and its hidden W can moreover be made strictly positive with the same determinant objective, so the hardness holds even if W is also required nonnegative. Input entries are short rational numbers and rank grows linearly with the source variable count.

By the Valiant–Vazirani isolation theorem this answers the named NM-01 polynomial-solvability question negatively unless NP⊆BPP (in particular a deterministic polynomial decision procedure would imply NP=RP). The same holds for any polynomial-time feasible approximation whose determinant objective is at most 3/2 times optimal, or a one-sided approximate value in [OPT,(3/2)OPT]. For the simplex-volume rather than squared determinant objective the corresponding factor is sqrt(3/2). No assumption that the algorithm checks the promise. No claim of deterministic many-one NP-hardness from unrestricted SAT, of impossibility unconditionally without standard complexity separation, or of hardness for a fixed expansion bounded away from the boundary p≈sqrt(r−1). This is a general numerical matrix-factorization optimization result, not a reconstruction attack or cryptographic application.

**Direct prior gate.** [Gillis, Nonnegative Matrix Factorization, SIAM 2020, §4.3.3.6, Definitions 4.15/4.42 and Theorem 4.43](https://doi.org/10.1137/1.9781611976410), records the polynomial-solvability conjecture under SSC, attributed to [Fu–Huang–Sidiropoulos–Ma, IEEE Signal Processing Magazine 2019, §VIII](https://doi.org/10.1109/MSP.2018.2877582). [Barbarino–Gillis–Saha, arXiv:2511.04291, §5](https://arxiv.org/html/2511.04291#S5), explicitly ask about complexity under expanded p-SSC after noting general NP-hardness and polynomial small-rank/separable cases. [Gillis–Luce, arXiv:2402.06019](https://arxiv.org/abs/2402.06019) prove difficulty of checking a supplied H for SSC, NOT the promised-input optimization tackled here. The current [OpenProblemsInNLA NM-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/nonnegative-and-positive-factorizations/NM-01/README.md), Nov27 2026 status, preserves the rational-input decision, stronger partial bounded vertex-surplus algorithm and the obstruction for some SOS approaches; it explicitly leaves unbounded-surplus SSC open. We do not use that partial algorithm or any ellipsoid oracle. The present reduction instead constructs instances with an exact hidden regular-simplex contact frame of unknown orientation and unknown radius, both YES/NO satisfying the original promise. The standard [Valiant–Vazirani, 1986](https://ics.uci.edu/~vazirani/ValVaz.pdf) randomized reduction is a named complexity input, not a new isolation construction. Current direct arXiv/GitHub/2025–26 searches for SSC promise, min-volume simplex complexity, identifiability and constant-factor hardness found no equal-scope negative resolution. Bounded prior assessment, not absolute precedence.

## 1. Polynomial Boolean encoding by regular-simplex sign orbits

Let F be a 3-CNF on N variables with the zero-or-one-satisfying-assignment promise. Use signs true=+1, false=−1. Introduce a mode variable t. In addition to F variables z_1,...,z_N impose clauses

    (t OR NOT z_i), i=1,...,N,
    (NOT t OR C), for every clause C of F.

Thus t=−1 forces precisely the known fallback assignment (all original z_i=−1); t=+1 admits exactly assignments satisfying F. The new formula has width at most four, allows width-one clauses, and has exactly one fallback assignment plus as many ordinary assignments as F. Empty clauses of F reduce to a unit NOT t; no impossible empty clause in this new formula. If F originally comes from an isolated circuit, express it as 3-CNF using the standard fixed-fan-in Tseitin gate equations with a *unique* extension for each input assignment and an asserted output bit. This is polynomial and preserves the zero/one promise.

Choose k>=3 minimal with D=2^k−1 and D−k≥N+1. Write r=D+1. Coordinates x_j of R^D are indexed by nonzero j∈F_2^k. The k coordinate vectors e_l are gauge labels; the other D−k labels identify Boolean variables including t and all original z_i, with any spare labels fixed false by unit clauses. At a sign corner x∈{−1,+1}^D define

    z_j(x)=x_j Π_(l:j_l=1) x_(e_l),    j not a gauge label.

Each gauge-invariant variable uses at least three sign coordinates, since non-gauge j has at least two 1 bits. Each original width≤4 clause uses a coordinate support J consisting of ≤4 non-gauge labels and ≤k gauge labels; |J|>=3. For each of its forbidden sign assignments s on J add the *literal linear inequality*

    Σ_(j∈J) s_j x_j ≤ |J|−2.                                     (1)

There are at most 2^(k+4)=16r such assignments per clause, enumerated explicitly by evaluating the products defining the invariant variables. A non-forbidden sign configuration obeys (1) because at least one sign differs, whereas the forbidden corner violates it by two. With the box −1≤x_j≤1, these inequalities define a full-dimensional bounded rational polytope P0 containing the origin strictly (|J|−2≥1). Its sign corners are EXACTLY the patterns whose invariant Boolean assignment satisfies the formula. No relaxation claim about its fractional vertices is needed.

For each g∈F_2^k, define the diagonal sign action D_g with (D_g)_{jj}=(-1)^(g·j). The invariants z_j are unchanged under it, since j=Σ_l j_l e_l. Conversely on corners with given invariants every choice of k gauge signs fixes all other coordinates and arises from this group action on the corner with all gauge signs +1. Thus the admissible corners are disjoint full orbits of size r, one for each Boolean assignment. For any starting sign corner s, its orbit vectors s_g=D_g s obey

    Σ_g s_g=0,
    s_g^T s_h = r−1 if g=h and −1 otherwise,
    Σ_g s_g s_g^T = r I_D.                                     (2)

These follow from character orthogonality including the trivial character (omitted from the coordinate list). Each orbit is a centered regular D-simplex. A fixed orbit is known: the fallback Boolean assignment with all gauge signs initially +1. On a zero-or-one source formula there is either exactly this fallback orbit or this plus exactly one ordinary orbit, whose orientation is not supplied. D is O(N+1) by minimality (and k≤log_2 r). All clause-cut normals have coefficients in {0,±1} and short integer intercepts.

## 2. Coupled short rational caps remove only the fallback corners and set an exact constant determinant gap

Put η=1/(4D), c=1/(2D), α=1−η, K0=1+c(D−1). For every known fallback sign corner s_g and every internal coordinate i impose the additional inequality

    (s_g)_i x_i + c Σ_(j≠i) (s_g)_j x_j ≤ α K0.                (3)

Let P be P0 intersected with these rD halfspaces. They all have strictly positive intercept and short rational coefficients. They do not cut any *other admissible sign corner*: at any other corner t differing from s_g at least one coordinate, the left side is at most K0−2c (the smallest coefficient magnitude is c), while ηK0<2c. Each α s_g belongs to P: it belongs to P0 by convexity and the origin, and every (3) at that scaled sign corner is at most αK0 (equal for its own s_g). Thus P is bounded, full-dimensional, strict origin, with all fallback scaled corners present. All constraints are written as a^T x≤b with b>0 and ||a||_∞≤1. Both a and b have denominators dividing 8D², and every original/added b is ≥α>0.

If F has exactly one satisfying assignment, P contains the full ordinary sign orbit, and its maximum squared Euclidean norm is D because of the box. Equality in the box forces every coordinate magnitude one. By (1),(3) the complete maximum-norm set is precisely that one ordinary orbit: the fallback original corners are excluded, all other sign corners violate an original clause inequality. This includes fractional points: equality in Σ x_j²≤D has no fractional case.

If F is unsatisfiable, we claim that the *only* points of P with squared norm at least α²D are the scaled fallback corners. Suppose x∈P and ||x||²≥α²D. Then

    Σ_j (1−|x_j|) ≤ D−||x||² ≤ D(1−α²)<1/2.

The signs s=sign(x) are defined everywhere (indeed every coordinate absolute value >1/2). If this corner violated any clause cut at sign vector s itself, there is a literal emitted inequality (1) with its restricted pattern; the left side at x would exceed |J|−1/2, violating (1). Thus s is admissible, hence in the known fallback orbit. Write d_j=1−s_j x_j=1−|x_j|, e=Σ_j d_j−Dη, and u_j=d_j−η. Its own caps (3) give

    (1−c)d_i + c Σ_j d_j ≥ ηK0,                                (4)

for every i. Summing shows e≥0. Equation (4) also gives u_i≥−c e/(1−c). The total negative part of u is ≤D c e/(1−c); since its sum is e,

    Σ |u_i| ≤ [1+2Dc/(1−c)] e < 3e.

Since each d_i≤1/2 and η>0, max |u_i|≤1/2. Compare the norm to the scaled corner exactly:

    ||x||²−Dα² = −2α e+Σ u_i²
                ≤ −2α e+(3/2)e <0    if e>0                 (5)

because α≥27/28>3/4 (D≥7). For e=0, (4) implies every u_i≥0 and sum zero, hence all d_i=η and x=αs. This proves the claimed exclusivity, not just a non-strict bound. In particular P always has a complete regular simplex of maximal-radius points and *exactly those r points* in each promised case. Their common coordinate magnitude is a (temporarily hidden) scalar a=α in the no case or a=1 in the yes case. Their squared norm is a²D.

**Quantitative margin for noncontact vertices.** Let γ=1/(100D²). Every vertex of P other than those r contacts has norm²≤a²D−γ. Here is a proof independent of the bit length of vertex solving. Every inequality slack at a contact a s has denominator dividing 8D²; a nonzero slack is ≥1/(8D²). If v is a vertex distinct from a specified contact, at least one constraint active at v is inactive at that contact: otherwise the active normals, spanning R^D at the vertex, would force v to equal that contact. Since ||a_constraint||_∞≤1, this gives ||v−a s||_1≥1/(8D²) for any distinct contact.

Now suppose Δ=a²D−||v||²<γ. In the yes case Σ(1−|v_j|)≤Δ, so the sign corner is admissible by the preceding clause argument. It cannot be fallback: its own coupled caps enforce Σ d_j≥Dη=1/4, which contradicts Δ<γ. It is therefore an ordinary contact, and ||v−s||_1≤Δ<γ, contradicting the slack bound for distinct vertices. In the no case Σ d_j≤D(1−α²)+Δ<5/8; again the sign corner is a fallback. The same derivation as (4) gives e≥0 and Σ|u_i| ≤ [1+1/(1−c)]e ≤(27/13)e (since c≤1/14). Here max |u_i|≤5/8. Consequently Σu²≤(135/104)e, and Δ=2α e−Σu²≥e/2 since α≥27/28. It follows ||v−αs||_1=Σ|u_i|<6Δ<6/(100D²)<1/(8D²), a contradiction. This proves γ. In particular, as P is a bounded polytope equal to the convex hull of its vertices,

    P ⊂ conv( {a s_g contacts}, {x : ||x||²≤a²D−γ} ).         (6)

The margin concerns noncontact vertices, not all noncontact points; edges can approach a contact continuously. No facet enumeration, vertex enumeration or hard optimization is needed for writing P.

## 3. Exact rational input and both SSC promises, including expansion

List the actual constructed inequalities as l_j^T x≤b_j (positive b_j), including boxes. Define K=P^°={y: h^T y≤1 for every h∈P}, and take its explicit V-representation

    K=conv{ y_j=l_j/b_j }.                                    (7)

This is the elementary polarity identity: the polar of the RHS hull is exactly the defining H-polytope P, and bipolarity holds because these closed convex bodies contain zero. In particular no knowledge of the contact frame is needed to form the input X whose j-th column is (1,y_j) in R^r. Since P bounded and strict origin, K is full-dimensional, hence rank X=r and at least r columns. Both cases have the same polynomial size and rational input encoding, τ=r^r can be computed as an integer with O(r log r) bits. Recall that the maximum-norm contacts are exactly one regular simplex of the form a s_g, a∈{1,α}.

Let S be the r×D matrix with rows s_g^T from that (unknown) orbit. Equations (2) give S^T S=r I_D, S S^T=rI_r−11^T, S^T1=0. The containing ball for P and the inclusion of its contact simplex yield, by polarity,

    B(0,1/(a√D)) ⊂ K ⊂ {y: a s_g^T y≤1 for all g}.             (8)

The right set is the regular dual simplex with vertices w_g=−s_g/a. In fact its barycentric coordinate functions are

    h_g(y)=(1−a s_g^T y)/r,    Σ h_g=1,   Σ w_g h_g(y)=y.       (9)

These equalities follow directly from the actual character identities. Thus W columns (1,w_g) form a nonsingular r×r matrix, and H columns h(y_j) are nonnegative stochastic with X=W H. These are rational even though not given, and have short bit lengths.

First SSC: the map h of (9) sends B(0,1/(a√D)) exactly to the ball centered at 1/r in the hyperplane 1^T h=1 of squared radius 1/(rD), because ||h−1/r||²=(a²/r)||y||² and S maps onto 1^⊥. This is the section of \(\mathcal C_r=\{u\ge0:1^Tu\ge\sqrt{r-1}||u||\}\) at 1^T u=1, with nonnegativity automatic there by Cauchy–Schwarz (equivalently it is the standard simplex's inscribed ball). Hence cone(H) contains \(\mathcal C_r\).

Second SSC, stronger dual boundary form: for a nonzero q in cone(H)^*, write t0=1^T q. Since K includes a neighborhood of zero, (9) implies t0>0: t0≥0 by evaluating at y=0, and if t0=0 all small ±y force S^Tq=0, so q=0. The inequality q^T h(y)≥0 for every y∈K is then exactly p_q∈P, with

    p_q = a S^T q/t0,
    ||p_q||² = a²(r||q||²−t0²)/t0².                           (10)

Since P's maximum squared norm is a²D, (10) gives t0≥||q||. Equality occurs iff p_q is a maximal-radius point a s_g, which by injectivity of q↦(S^Tq,1^Tq) means q=t0 e_g. Conversely each e_g is dual feasible and has equality. Thus the strong SSC boundary condition is literally \(\operatorname{cone}(H)^*\cap\{q:1^Tq=||q||\}=\bigcup_g\mathbb R_{\ge0}e_g\). In Gillis's weaker original formulation, suppose an orthogonal Q has cone(H)⊂cone(Q); its columns q_i are dual feasible. Each has norm one and 1^T q_i≥1. Orthogonality gives Σ_i(1^T q_i)^2=r, hence all equal one and Q must be a permutation matrix. The required original SSC therefore holds on BOTH cases, and not only on a generic subset or after inferring unknown W. We have also proved the stronger definition used in later literature.

Expanded p-SSC from (6): polarizing the convex hull inclusion gives

    K ⊃ conv{w_g} ∩ B(0,1/sqrt(a²D−γ)).                     (11)

For p²=D−1/(1000D³), every u∈Δ^r with ||u||²≤1/p² is attained in K by h from (9): its physical y lies in the dual simplex and has squared norm ≤(r/p²−1)/a² ≤1/(a²D−γ). The latter inequality is equivalent to p²≥D−γ/(a²r−γ), which holds since a≤1, r=D+1≤8D/7, γ=1/(100D²). Therefore \(\mathcal C_p=\{u\ge0:1^Tu\ge p||u||\}\subseteq\operatorname{cone}(H)\) with a genuine common positive expansion (inverse-polynomial in D), including the exact rank growing with the original instance. We do not claim hardness for a fixed ratio p/sqrt(D)<1. This addresses the expanded-scattering direction nearer the boundary without pretending to resolve far-from-boundary regimes.

## 4. Exact optimum, constant-gap complexity, and positive data

The regular W of (9) satisfies W^T W=11^T+a^-2(rI−11^T) from (2), and hence

    det(W^T W)=r^r a^(-2D).                                    (12)

We show directly no smaller determinant can be obtained, without invoking an uncomputed optimization or assuming exact recovery. Consider any feasible X=W' H', H'≥0, 1^TH'=1^T. Rank X=r means W' invertible and H' full row rank, so first row of W' is 1^T (both this row times H' and 1^T H' give the literal first row of X). Its remaining coordinates are vertices w'_i of a full-dimensional simplex containing K. Let row i of (W')^-1 be (a_i, b_i^T). Then h'_i(y)=a_i+b_i^Ty are nonnegative on K and Σ_i a_i=1. From (8) the first part gives a_i≥||b_i||/(a√D). Apply Hadamard determinant inequality to (W')^-1 diag(1,a^-1 I_D). Each row has squared norm a_i²+a^-2||b_i||² ≤(D+1)a_i². Therefore

    |det(W')|^-1 a^-D ≤ r^(r/2) Π_i a_i ≤ r^(-r/2),

by arithmetic–geometric mean. Thus det((W')^T W')≥r^r a^-2D, achieved by the explicit hidden regular W. SSC also forces uniqueness up to permutation, but the optimum proof itself only needs (8) and the exhibited factor. With τ=r^r, yes optimum =τ and no optimum =τ(1−1/(4D))^-2D> (3/2)τ, by strict Bernoulli on (1−η)^-2D. This separates even (3/2)-factor feasible approximations and upper-value approximations. The analogous minimum volume gap is strictly >sqrt(3/2), since all feasible vertices have first row one and are an affine (r−1)-simplex.

All coordinates of the explicit y_j have absolute value ≤1/α<2, and all hidden w_g have absolute value 1/a≤1/α<2. If nonnegative original data or a nonnegative W is desired, replace each input y_j by y_j+2·1_D, and use the same translation on hidden vertices. This is multiplication on the left by an invertible r×r row shear of determinant one, so det(W^T W) is exactly unchanged for every W. The original unconstrained minima map bijectively to the translated unconstrained minima, and the hidden strictly positive factor is feasible for the stronger nonnegative-W model, proving the same optimum there. H is entirely unchanged, hence both SSC conditions and p-expansion are preserved.

Sizes: r≤O(N+1), number of inequalities O(rD+(#clauses+N+D)r); even writing every dense rational column costs polynomial in the source length. All coefficients of (1),(3),(7) have O(log r) bits; threshold has O(r log r) bits. The proof never uses an algorithm to find the unknown ordinary orbit. The deterministic reduction applies to the promise of zero or one solution. Valiant–Vazirani maps an arbitrary SAT instance to such formulas, with zero preserved on unsatisfiable instances and probability inverse-polynomial of exactly one on satisfiable instances. The 3-CNF gate encoding has unique auxiliary extension. A hypothetical polynomial randomized solver on promised NMF instances (running in polynomial time on all inputs) can be amplified per oracle call to inverse-polynomial error: all trials on unsatisfiable formulas have the proved no promise, whereas satisfiable formulas have inverse-polynomial fraction of correct yes-promise trials, regardless of oracle behavior on multi-solution trials. Independent polynomial repetition and acceptance if any trial returns yes yields a BPP algorithm for SAT (and if the promised solver is deterministic, RP). This establishes the stated complexity consequence, not a claim that checking the promise itself is the hard task. For exact decision the threshold is τ, for a 3/2 approximation use (3/2)τ.

## Reproduction scope

The exact checker constructs the literal clause-cut and fallback-cap input banks for small sign-character dimensions and source formulas, exhausts sign corners to distinguish fallback/unique/multiple orbits, checks the regular-simplex Gram, actual contact/cap/radius and near-corner algebra, explicitly recovers the rational X=W H and dual-boundary contact maps for promised examples, and checks determinant, positivity translation, expanded-SSC radius and constant-gap inequalities. The quantified proofs above, not finite tests or solving a hidden SAT instance at large dimension, establish the general reduction. The Valiant–Vazirani input and complexity separation are named standard premises.
