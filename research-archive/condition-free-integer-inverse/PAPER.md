# Full exact inverse of arbitrary integer matrices in worst-case output-size bit complexity

**Abstract.** We give a Las Vegas algorithm computing the complete exact rational inverse of any nonsingular integer matrix in bit complexity essentially equal to the worst-case number of bits in the explicit output. The method uses random short integer left/right gauges to control the leading-prefix inverse quantiles, the arithmetic determinant bound to grade the lifting precision, and certified selected integer-part banks together with known exact fractional residues. Low-rank bordering identities assemble the full inverse at absolute accuracy sufficient for exact integer rounding. A trial is verified even on a bad gauge. Neither a conditioning promise nor a nonclassical matrix multiplication exponent is needed.

## 1. Theorem and comparison

For every nonsingular integer n×n matrix A with entry bitlength at most B (B>=1), a Las Vegas algorithm returns the complete exact rational inverse as a dense integer numerator matrix and one positive integer denominator in expected soft-O(n³(B+1)) bit operations. With a predetermined soft-O(n³(B+1)) work cap per independent trial, it may instead report failure with probability at most a fixed constant <1, but any accepted output is correct. No conditioning premise; no arithmetic exponent improvement or hardware claim. Even classical matrix multiplication suffices for this bound. This is optimal up to logarithms in worst-case explicit output size: a unimodular A=I−2^(B−1)J with the nilpotent one-step lower shift J has inverse entries 2^((B−1)(i−j)) below the diagonal, totaling Theta(n³B) bits for B>=2. For constant entry height, I−J−J² has below-diagonal Fibonacci entries and the same cubic bit order. If sign bits are included in the magnitude bound, decrease the power in the shift by one, with the same asymptotic lower bound for growing B.

Storjohann, *On the complexity of inverting integer and polynomial matrices* (author manuscript 2008, Comput. Complexity 2015 DOI10.1007/s00037-015-0106-7, https://cs.uwaterloo.ca/~astorjoh/inverse.pdf), §1/§5, gives soft-O(n³(log||A||+log κ(A))) for the full inverse, output-size for well-conditioned A but potentially larger for arbitrary A. Birmpilis–Labahn–Storjohann (BLS), *A fast algorithm for computing the Smith normal form with multipliers for a nonsingular integer matrix*, https://arxiv.org/abs/2111.09949v2, JSC 2023 §§3,9, solves the proper **fractional part** problem with no condition-number dependence and explicitly distinguishes it from the full inverse (p.36). We use their Lemma 13, Theorem 17, Theorem 57 and Lemma 58. The distinction is between their condition-independent compact proper-fraction calculation and the complete explicit inverse. The classical homomorphic-imaging or quadratic lifting bound is soft-O(n^(ω+1)(B+1)). A stronger deterministic full-inverse bound soft-O(n^(ω(1,1,2))(B+1)) is recorded explicitly by Reuter, *Computing the Determinant via the Generalized Euclidean Algorithm*, https://arxiv.org/abs/2608.21932v1, §2.1, Corollary 1, using Klein–Reuter's 2025 generalized Euclidean algorithm and the linear-system lifting framework (here ω(1,1,2) is the rectangular matrix multiplication exponent). Our theorem attains the cubic worst-case explicit-output order without a new matrix multiplication exponent, with expected Las Vegas rather than deterministic work; we do not claim a derandomization of Reuter's bound. Neither a new Smith form algorithm nor a new fractional part algorithm is claimed.

New method: a random short integer gauge makes **all leading principal submatrices** have inverse norms proportional up to polynomial factors to the corresponding singular-value quantiles of the original A. Integrality bounds the total adverse logarithmic spectral scale. At geometrically shrinking groups of prefixes, recover and *certify* the exact integer parts of only the selected new inverse rows/columns, supplementing BLS fractional parts; the area×precision budget is only O(n³(B+1)) up to logs. Exact low-rank bordering identities assemble the complete inverse to a small absolute error, then the original exact fractional residue makes integer rounding exact. A prefix-mass check controls all trial numerical errors even on bad gauges; no assumption of conditioning in an accepted trial and no reliance on a recent high-relative-accuracy SVD/eigenvalue theorem. No spectral computation is performed in the algorithm.

## 2. Random short integer gauge: all prefixes have controlled inverse quantiles

We may assume n>=2; n=1 is scalar division. Put b=B+ceil(log2(n+2))+C with a fixed sufficiently large constant (increase by a constant factor after forming the integer gauge as needed). Singular values of A are decreasing σ1>=...>=σn>0 and at most 2^b. Since integer det(A) is nonzero, its magnitude is >=1, hence for every t,

    1 <= product_i σ_i <= 2^(b(t−1)) σ_t^(n−t+1)
    1/σ_t <= 2^(nb/(n−t+1)).                                            (1)

This is an analysis only; the algorithm does not calculate singular values.

### 2.1. Elementary Gaussian prefix lemma

If G is a t×t matrix with iid standard real normal entries, then

    Pr[s_min(G) <= δ] <= C t^(3/2) δ.

Indeed on this event there is a unit vector x with ||Gx||<=δ, and one coordinate with |x_j|>=1/sqrt(t). The j-th column's Euclidean distance to the span of all other columns is therefore <=δ sqrt(t). Conditional on these other columns, a unit normal to their span has standard normal inner product with the independent j-th column. Its absolute value is <=δ sqrt(t) on the distance event, with probability <=C δ sqrt(t) by bounded normal density. Union over t columns. No delicate asymptotic random matrix theorem is needed.

Let G_U,G_V be independent n×n iid standard normal matrices. Round each entry to the common dyadic step h=2^-ceil(C_h log2(n+2)), for a large fixed constant C_h, and write their rounded versions as h U,h V with integer U,V. For now reason with Gaussian samples before finite implementation. On a normal tail event of probability at least 0.99, all entries have absolute values <=R−1 with R=ceil(C_R log2(n+2)), and consequently U,V have O(log n)-bit entries and operator norm at most n(R+1)/h. Use δ=(n+2)^-6 times a sufficiently small absolute constant, with n h<=δ/2.

For each t let Q_t be any fixed orthonormal n×t frame of the top t right singular space of A (ties arbitrary). The t×t matrix Q_t^T (G_V)[:,1:t] has iid standard normals. By the elementary lemma and union over all t, except probability <1/100 (adjust constants),

    s_min(Q_t^T h V[:,1:t]) >= δ/2 for every t.

The rounding perturbation is bounded by n h in operator norm before A is applied. Thus for every vector x of t entries,

    ||A h V[:,1:t] x|| >= σ_t ||Q_t^T h V[:,1:t] x|| >= (δ/2) σ_t ||x||.

This does not require any rounding tolerance proportional to the tiny σ_t. It also proves full possible column rank, even for extremely ill-conditioned A.

Conditional on any such **actual rounded V**, fix an orthonormal basis W_t of the column space of A V[:,1:t]. The independent t×t matrix (G_U)[:,1:t]^T W_t is again iid standard normal. Apply the same lemma and rounding perturbation bound, union over t, to obtain with conditional probability >=0.99

    s_min((h U[:,1:t])^T W_t) >= δ/2 for every t.

Therefore all leading prefixes of the actual short integral matrix

    K = U^T A V,     K_t = K[1:t,1:t]

satisfy

    s_min(K_t) >= h^-2 (δ/2)^2 σ_t >= σ_t / poly(n).                         (2)

This is independent of condition number, and rounding is before multiplication, in the input spaces of the Gaussian projections. K_n nonsingular implies U,V nonsingular. The gauges are not assumed orthogonal or near unitary; their operator norms are polynomial in n, which suffices for the final transform. On the good event (1),(2) give

    ||K_t^-1|| <= 2^(C0 n b/(n−t+1))                                       (3)

with one absolute C0.

### 2.2. Actual finite sampler

Implement the rounded Gaussian gauges without a real-number oracle. Each entry is drawn from the dyadic grid of step h in [-R,R] with acceptance weights proportional to w(x)=exp(-x²/2), independently. Uniform grid proposals use random bits with exact rejection to handle the grid size; each such bit-rejection loop has success probability at least 1/2 per attempt and is also capped at O(log(n+2)) attempts, with a large constant so all such bounded loops together fail with probability <1/100 (abort otherwise); accept with probability approximated to additive <=2^-q0, q0=ceil(C_q log2(n+2)). Evaluate the exponential by ordinary truncated power series/range reduction on |x|<=R, at the required absolute tolerance. This has polylog(n) bit cost (R=O(log n), so polynomial bounds on the exponent and the required precision). Using q0 random bits and integer comparison changes the acceptance probability by at most another 2^-q0. The ideal discrete acceptance probability is Omega(1/R), since the grid points in [-1,1] already contribute. The approximate weights preserve this bound. Cap O(R log(n+2)) independent proposals per entry, with sufficiently large constant, so union failure over both n² entries is <1/100.

For quantitative correctness of this finite discretization, compare weights h w(x) with unnormalized probabilities of a continuous normal rounded to the cell centered at x (truncated to the included cells). Since w has bounded derivative, each weight changes by at most C h². Summing over O(R/h) cells and normalizing by a mass bounded below by an absolute constant gives total variation O(Rh). Replacing the weights by acceptance probabilities accurate to 2*2^-q0 gives an additional O(R 2^-q0) total variation after normalization. The omitted Gaussian tails outside [-R-h/2,R+h/2] have probability <n^-C for R chosen above. Thus the joint distribution of both finite gauges, excluding the bounded abort, differs from rounded Gaussian gauges on the required events by <1/100, by coupling/union over 2n² independent entries with large fixed precision constants. Work and random bits are soft-O(n²); all generated values bounded deterministically by R/h integers. This proof justifies the Gaussian event for the actual finite algorithm, not sampling with unbounded bitlength. A trial with all desired bounds (3) thus has probability at least, say, 0.8.

Form K by two exact integer matrix multiplications. Its entries have at most O(b) bits deterministically, because U,V bounded polynomially. Ordinary cubic short integer products suffice and cost soft-O(n³ b); replace with fast MM if convenient. The same applies to all prefix inputs. Abort/reject a bad trial later rather than assuming (3) at run time.

## 3. Prescribed prefix sizes and precision budgets

Choose t_0=0 and t_j=n−floor(n/2^j), j=1,..., until t_j=n. All consecutive groups J_j={t_{j−1}+1,...,t_j} are nonempty. Put k_j=|J_j| and r_j=n−t_j+1; the floor identities give k_j<=r_j, including the last group. Put the known integer height bound

    H_j = ceil(C1 n b / r_j),

where C1 is a sufficiently large absolute constant, e.g. >16 C0. It is monotone, >=b, and on a good trial (3) gives ||K_{t_j}^-1||<=2^(H_j/8). Regardless of gauge success,

    k_j H_j = O(n b),      sum_j k_j H_j = O(n b log(n+2)).                  (4)

This predetermined schedule obviates estimating singular values. Denote M_j=K_{t_j}. For each prefix first **certify its nonsingularity** by computing determinant modulo a short prime. One random prime can serve all prefixes (sampled independently of gauges in a sufficiently large polynomial-size interval in n,b; exact primality testing and capped rejection suffice); on nonsingular prefixes the product of their nonzero integer determinants has O(n b log n) bits, so with probability >0.99 this prime divides none. A nonzero modular determinant proves the integer prefix nonsingular, regardless of any bad gauge. Reject otherwise; never invoke a nonsingular algebraic subroutine on an uncertified prefix. All such pretests cost soft-O(n³ b) using classical short-field matrix arithmetic over O(log(n b))-bit primes.

## 4. Selected exact inverse entries, with verification under failed gauges

Let N be the global dimension n. For integer nonsingular M of dimension t<=N and O(b)-bit entries, select k coordinate rows or columns, with prescribed H>=b and kH=O(Nb) (we do NOT assume ||M^-1||<=2^H for correctness on an accepted trial). Algorithm returns either the exact entries or explicit failure. If ||M^-1||<=2^(H/8) it succeeds apart from the controlled Las Vegas failures of primary arithmetic routines. Work per attempt is

    soft-O(N^a b + N²k b + N²k H),                                         (5)

for any admitted arithmetic exponent a<=3 as in BLS; classical a=3 suffices. The last term verifies the integer parts. Here is the proof.

**Fractional part known exactly.** Use BLS arXiv:2111.09949v2 Thm.57 (§9) to compute largest Smith invariant s>0 and outer-product adjoint formula for Rem(s M^-1,s), in soft-O(t^a b) Las Vegas. For each requested column apply Lemma 58 to its coordinate vector, time O(t M_bit(log s))=soft-O(N² b), since log s<=O(N b). For rows transpose (or transpose formula). If s=1 residues all zero. Thus for requested column bank E (the t×k coordinate matrix) the true proper fractional part is F/s entrywise with F integral and 0<=F_ij<s. M^-1 E=Z_true+F/s for an integer matrix Z_true. The computation does NOT extract any full ill-conditioned numerators.

**Controlled-size candidate for integer part.** Choose a BLS Lemma 13 lifting modulus X coprime to det M, with log X=Theta(b). To ensure the latter even if M's actual height is much smaller than b, and enforce a bank dimension N in Theorem 17, use the padded block diagonal matrix diag(M,2^ceil(b),I) of dimension N+1 in the modular solve only. It is nonsingular, log max-entry Theta(b); Lemma 13(iii),(iv) give log X=Theta(b). Its inverse on the requested original coordinates is exactly that of M. gcd(X,s)=1. Work modulo X^ell chosen by the smallest ell with X^ell>4(2^H+2), hence ell=O(1+H/b) and k ell=O(N). BLS Theorem 17 computes the original block of M^-1 E mod X^ell by short-matrix/digit-bank operations in soft-O(N^a b), not a full inverse at high precision. Subtract the known F/s modularly (unit denominator), and center each integer residue to obtain Z. Entries of Z have O(H+b) bits deterministically. If true |Z_true|<=2^H+1 then it is exactly Z; if not, an erroneous alias is possible and must be detected. Reading/reducing known fraction numerators and denominator has only O(Nb) bits each, total soft-O(N² k b).

**Exact verification eliminating aliases.** The t×k matrix T:=M(F/s) is **integral** a priori: from F/s=M^-1 E−Z_true, obtain T=E−M Z_true. Also |T_ij|<=t maxabs(M), since each F_ij/s is in [0,1). Thus T itself is short even if Z_true is exorbitantly large. Compute it by rounding each F_ij/s to dyadic fractional precision C b+C log N, multiplying exactly by short M, then rounding each entry to the nearest integer. The absolute error is at most t maxabs(M) times the entrywise dyadic error, <1/4 by a fixed constant. So this recovers T EXACTLY using only short matrix arithmetic and quasi-linear division of fraction numerators; cost soft-O(N² k b) even with classical rectangular scalar products. No approximate test or exponent-spread assumption is involved. Now compute the exact integer product M Z by ordinary scalar products of O(b)-bit entries with O(H+b)-bit entries; work soft-O(N² k H), including exact summation and checking all t×k output cells. Accept iff

    M Z = E−T.

Because M is certified nonsingular and T exact, acceptance implies Z=Z_true. It is therefore an exact verification of the entire selected bank, even for a wrap alias on a bad gauge. Return Z+F/s with common denominator s when accepted. For row banks apply the same proof to M^T. The output entries have O(Nb+H)=O(Nb) bits (k>=1 and kH=O(Nb)). On a good gauge |Z_true|<=2^(H/8)+1, so the candidate is exact and verification always passes. This eliminates any reliance on a guessed norm or an unverified output in the final Las Vegas claim.

For each M_j request its last k_j columns C_j, last k_j rows R_j, and obtain their intersecting square B_j. By (5), (4) and sum k_j=n, all these exact bank computations/verification over O(log n) groups cost soft-O(n³ b). Specifically the short MM term O(log n)·n^a b and the terms n² k_j H_j sum to that bound up to logs. The exact residues and integer candidates, including those ultimately rejected, never exceed the prescribed bit sizes.

## 5. Verified prefix rounding and low-rank reconstruction

Every certified prefix M_j is nonsingular, so, using M_0 empty, write the Schur complement T_j of its preceding principal prefix M_{j−1}; then B_j=T_j^-1. Standard exact block inversion shows

    M_j^-1 − diag(M_{j−1}^-1,0) = C_j B_j^-1 R_j.                           (6)

For off-diagonal blocks X,Y, C_j=[−M_{j−1}^-1 X;I] T_j^-1 and R_j=T_j^-1[−Y M_{j−1}^-1,I], proving (6), also for the first group. Embed right side into the first t_j rows and columns of full n×n zero arrays. Telescoping gives exact K^-1. Multiplying each rank contribution by short gauge matrices gives exact

    A^-1 = sum_j (V[:,1:t_j] C_j) B_j^-1 (R_j U[:,1:t_j]^T),                 (7)

since K=U^T A V. Neither U nor V is orthogonal, but both are nonsingular by the full prefix determinant certification, which suffices. Their deterministic magnitude bounds are polynomial in n. Use (7) directly rather than multiplying a full high-precision inverse by a full matrix at the end.

**Unconditional precision guard on each accepted group.** Process groups in chronological order. Maintain a dyadic prefix approximation Y^K_{j−1} of the actual M_{j−1}^-1 with maximum-entry absolute error <1/8. Check |Y^K_{j−1}|_max<=2^(H_{j−1}) (for empty prefix trivially true); reject the gauge if this fails. Then ||M_{j−1}^-1|| <= n(2^(H_{j−1})+1), a rigorously certified log-height bound for the next step. This check is independent of the unknown singular values. At group j, the exact selected inverse banks from §4 already have absolute entry magnitudes <=2^(O(H_j)), because the verified integer candidates are centered at their prescribed lifting modulus and proper fractions <1. For the remaining inverse of B_j use

    ||B_j^-1||=||T_j||<=||K||+||K||² ||M_{j−1}^-1|| <=2^(C' H_j)

by the preceding norm check, monotonic H_j, O(b) height of K. In the first group simply T_1=M_1. Thus both B_j and B_j^-1, and all other factors of (6),(7), have logarithmic spectral norms bounded by O(H_j) on every accepted previous history. This is the essential proof against ill-conditioned bad gauge outputs; no a priori bound on an unchecked prefix is used.

**Actual short-by-scale numerical assembly.** Round all exact bank entries to an absolute fine dyadic grid with p_j=O(H_j polylog(N+2)) bits (including integer magnitude guards) so their operator errors are ≤2^(-C_2 H_j) N^(-C_3) for sufficiently large constants. Input conversion from exact rationals of O(Nb) bits has cost soft-O(N² k_j b), or soft-O(N² k_j b·polylog N) including requested grid length (H_j<=O(Nb)). Bbar_j remains invertible by resolvent, and its inverse differs from B_j^-1 by at most 2^(O(H_j)) times this rounding error. Compute Bbar_j^-1 to further such absolute tolerance by applying the SPD inverse recursion to Bbar_j^T Bbar_j and multiplying by Bbar_j^T.

For clarity this inverse kernel is elementary: for an exact SPD matrix with spectrum in [mu,R], recurse on leading half, form the Schur complement, and use the block inverse formula. Every exact Schur complement has spectrum within [mu,R] by minimizing over the eliminated coordinate. A standard absolute norm estimate on the constant number of product/addition nodes in this formula shows that if both child approximate inverse errors and the matrix grid errors are ≤e, the parent inverse/Schur errors are ≤C K^C e, where K=poly(N) max(1/μ,R,2). Choose the admissible spectrum boxes [μ/2^depth,2^depth R] for rounded recursive inputs; the chosen grid error must also be small enough to keep every actual Schur inside its box (Weyl bound). With depth D=O(log N), grid error smaller than δ/(C K^C)^{D+O(1)} and μ/(C K^C)^{D+O(1)} ensures both by simultaneous induction. Here log K=O(H_j+log N) even for bad gauges accepted thus far, so O(H_j polylog N) bits suffice. Each scalar fixed-grid division and integer multiplication takes quasi-linear bit complexity; even classical O(k_j³) total arithmetic in the inversion recursion suffices. All intermediate norms are bounded by fixed powers of K (or by 2^O(H_j polylog N) with the loose depth boxes), already paid in the bit precision. This is ordinary rounded block inversion analysis, not a high-relative SVD primitive.

Apply this to each group, form both its embedded rank-k contribution in (6) and its transformed rank-k contribution in (7) by exact dyadic products followed by grid rounding. Each chain has a constant number of matrix products with norms at most 2^O(H_j), and all operand errors can be made arbitrarily small inverse powers of these bounds with the chosen precision. Thus each of the two actual contribution errors in Frobenius norm is <1/[64(n+1)]. All dense products involving the group are rectangular with inner or exterior k_j (including multiplication by gauges). Even using classical arithmetic, the per-group work is soft-O(n² k_j H_j), including k_j³ inverse work. This sums to soft-O(n³ b) by (4). Round to a common fractional grid of step ≤1/[64(n+1)²] before accumulating, keeping possibly large integer parts exactly. Maintain two running n×n matrices (prefix inverse, padded; and transformed contributions), requiring at most O(n³ b polylog n) bits. Since at most n groups, triangle inequality and entrywise grid errors give maximum-entry absolute error <1/8 for each running prefix and <1/8 for the final transformed A^-1. Updating full accumulators costs soft-O(n³ b) (only O(log n) groups, largest entry bitheight O(nb polylog n)).

After adding group j, check the new prefix approximation max-entry bound ≤2^H_j and reject if false, for use in next group. This check **never rejects on a good gauge** by (3), the generous bound H_j and proved absolute error. Inductive order is important: at no point is a guessed high-precision inverse used to certify itself. Only exact certified C,R banks, previously checked prefix norms, exact algebraic identities (6),(7), and deterministic rounded error bounds are used. All bit budgets and arithmetic loops have the stated fixed caps even if a verification/bound fails. If needed, reject a numerical scalar operation outside the proven magnitude guard rather than allowing uncontrolled precision.

## 6. Final exact reconstruction, Las Vegas property, and total bit work

Use BLS §9 on original A to compute its largest Smith factor s and every exact proper fractional residue F=Rem(sA^-1,s)/s, by n applications of its compact formula (each O~(n² b), total O~(n³ b)). Let Y be the accepted transformed approximate inverse from (7). Since A^-1−F is entrywise integral and ||Y−A^-1||_max<1/8, rounding Y−F to nearest integer gives Z=A^-1−F exactly. Return sZ+Rem(sA^-1,s) and denominator s. Largest bitlength of a numerator is O(nb) by the determinant/minor bound, and exact final-cell arithmetic costs O~(n³ b). If a reduced rational representation is desired, do gcd per entry within the same bit bound. No need to perform an expensive final full matrix product for certification: the deterministic exact rounding argument and all prior accepted bank certificates ensure every output is correct.

Each trial uses a fixed finite sampler, short exact gauge formation and determinant pretests, O(log n) calls to BLS compact formulas and short modular bank solves with k_jH_j=O(nb), exact selected bank certification short×long, and numerical rank-k assembly with total mass (4). Each costs soft-O(n³(B+1)) bit operations including all read/write, rational conversions, big output. BLS failure procedures return verified results or FAIL. Repeating each primary Las Vegas call independently a bounded O(log(n+2)) times makes their total abort probability <1/20 (or cap expected costs using a fixed large factor and restart). Our additional gauge success probability is ≥constant 0.8 by §2, the nonsingular pretest probability ≥0.99 conditional on such a gauge, and all exact bank checks and prefix guards pass on the good event. Thus an independent capped trial succeeds with absolute constant probability, and on arbitrary accepted trials the previous verification/precision arguments prove exactness. Repeat to get expected soft-O(n³(B+1)) with no possibility of false success. For a supplied singular A the task is undefined; if desired use a known certified exact-rank algorithm beforehand (within this cubic bit bound) to return singularity.

No assumed asymptotic MM exponent below 3, no numerical condition promise, no high-relative SVD or eigensystem theorem required. The exact full inverse here goes beyond the already solved proper fractional part, by computing and verifying the complementary integer parts on graded prefixes and certifiably rounding their rank-k reconstruction, including badly ill-conditioned unimodular matrices. Worst-case explicit-output optimality is not instance-output-sensitive optimality, measured fixed hardware speed, or ordinary scalar exponent improvement. ## 7. Exact fixture replay

The standard-library replay exercises the exact algebraic interfaces with elementary operations on rational, integer and dyadic numbers, not the high-order arithmetic algorithms of BLS or the asymptotic work bound. It substitutes an independent elementary rational inverse only to obtain the exact fractional-residue oracle which BLS supplies. Candidate integer banks are computed from modular inverse residues, verified using the literal short-product rounding and exact integer product, and then assembled by actual rounded dyadic rank terms. A finite discrete Gaussian acceptance sampler is used, with Python Decimal evaluation in the fixtures.

The replay checks 16 full exact output fixtures (11 nonunimodular with nonzero denominator cases), 50 accepted prefix groups, 906 accepted exact selected row/column entries and 914 short fractional-product entries, 1,510 exact bordering coefficients, 3,811 rounded group coefficient controls and 641 final exact inverse entries. It includes inverse integer magnitudes of up to 846 bits; a deliberately ungraded gauge whose accepted prefix bounds and bank verification suffice; two rejected wrong/aliased integer-bank certificates, a rejected norm cap, and a forced singular-prefix pretest rejection. These are algebraic controls, not a timing benchmark or empirical proof of the trial success probability.

Replay with standard Python 3: python3 -B verify.py (compare to replay.json).
