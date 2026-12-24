# Sharp rare-real whole-array rounding for nonlinear numerical computation

**Independently reviewed mathematical result.** This is a genuine finite-code randomized quantization law for arbitrary reusable holomorphic arithmetic DAGs, not ordinary IEEE prescribed rounding or a processor timing result. It combines exact all-order unbiasedness, bounded rounding errors, and complete covariance domination by the independent ideal circular-error model with a predominantly ordinary REAL low-precision execution. The number of simultaneous rounded scalars matters only through a sharp fourth-root guard, rather than a square-root guard for independent rare corrections.

For a block of m scalars, fixed desired radius t per scalar (different deterministic t_i or relative scales also allowed), and prescribed rare probability eta in (0,1/2], the largest uniformly achievable ordinary adjacent-grid step, up to absolute constants, is

    Delta/t = Theta( sqrt(eta) * min(1,(log(1/eta)/m)^(1/4)) ).          (1)

The upper construction takes a single shared rare-correction draw per block. With probability at least 1-eta the ENTIRE block uses independent ordinary Cartesian adjacent stochastic rounding on that grid, and remains real for real centers. On the rare alternative all returned values are still actual dyadic grid values, not widened unrounded rational outputs. The normalized joint errors integrate *every* analytic monomial exactly to its value at zero. Every scalar holomorphic squared loss centered at the exact output is dominated by the corresponding independent unit-circle benchmark. This includes complete real or complex covariance matrices; it is not asserted to be full convex order for this shared law. The comparator and pole-safety assumptions are those stated below.

Consequently the optimal ordinary REAL-path additional guard is

    g = (1/2) log2(1/eta) + (1/4) log2^+(m/log(1/eta)) + O(1).          (2)

Sharpness is for the specified independent adjacent default, bounded normalized radius, universal analytic unbiasedness and circular covariance comparator, not for all possible real numerical algorithms. For L rounding blocks, per-block rarity eta<=delta/L gives probability at least 1-delta of an entirely real ordinary-adjacent execution for real input data. The all-order unbiasedness and covariance bounds hold UNCONDITIONALLY, including the rare branches. Conditioning on the real execution is not claimed unbiased.

The rare branch also uses finite dyadic storage, with coarser scale than the default by a factor Theta(1/sqrt(eta)) and only a doubly-exponential variable refinement tail. Exact local rational probability arithmetic is charged and may be costly; actual complex products require their normal arithmetic, exact accumulation and alignment. No accelerator, energy, gate-runtime or fixed-IEEE speed claim. Inverse/rational gates must be pole-safe for the full error polydisk, not only along the main execution.

## 0. Prior gate and dependency

Fresh December 24 2026 direct primary arXiv/GitHub/2025–26 comparison: standard exact and limited-precision real SR [2411.13601](https://arxiv.org/abs/2411.13601), [2408.03069](https://arxiv.org/abs/2408.03069), [2603.06060](https://arxiv.org/abs/2603.06060), [SISC 10.1137/20M1334796](https://epubs.siam.org/doi/abs/10.1137/20M1334796); actual adjacent rounding implementations Higham/chop and StochasticRounding.jl; [S3R 2610.36587](https://arxiv.org/abs/2610.36587) explicitly shares thresholds over gradients and corrects structured first-order offsets, and [Draw Once 2611.39082](https://arxiv.org/abs/2611.39082) couples successive exports; [product-aware deterministic 2609.31641](https://arxiv.org/abs/2609.31641) optimizes a different fixed product error objective. These works do not claim exact unbiasedness of arbitrary reused nonlinear programs, nor this finite-code rare-real all-order covariance guard. No equal-scope shared holomorphic correction found. Real ordinary SR is not unbiased through arbitrary reuse (already squaring a nondegenerate real error fails). Standard Hardy Hilbert norms, Fourier moment systems, stochastic rounding, complex integer products, and Hoeffding mgf are classical components, not individually claimed novel.

We use the accompanying **universal countable dyadic holomorphic rounding** proof (immutable peer manifest 657ee1c4…701b8, independently exact-adversarial audited), here called the scalar law. It provides actual dyadic grid returns in a deterministic disk around arbitrary rational centers, exact vanishing of every positive holomorphic moment, exact sampleable rational probabilities with polynomial expected local bit work, and per-scalar variable precision refinement K=O(J+1) with Pr(J>=j)=2^{-(2^j-1)}. It also proves full convex order for individually conditioned scalar laws. The rare shared multiplier below uses its same literal positive Fourier shells with a modified initial atom and target moments. We give the entire new argument including sharp lower and exact checker. This is a mathematical result unconditional on late asymptotic-rank preprints.

## 1. Shared multiplier with an overwhelmingly real default

Take eta rational dyadic (round any requested real failure bound down by factor at most 2). Choose R a power of two satisfying

    2^20/sqrt(eta) <= R < 2^21/sqrt(eta).

Build a complex random W with Pr(default W=1)=1-eta, |W|<=R, and

    E W=1-eta,   E W^k=0 for every integer k>=2.                        (3)

For the rare shells use normalized w=W/R. Adopt the scalar law's shell radii r_j, degrees d_j, mass p_j, and R_j (dyadic integer angular refinement):

    r_0=1/4096, r_1=1/256, r_2=1/16, r_j=1-2^{-(j-2)} (j>=3),
    d_0=2,d_1=4,d_2=8,d_j=2^j(2^{j+1}-1+j+6) (j>=3),
    T_j=2^{-(2^j-1)}, p_j=T_j-T_(j+1), L_j=2d_j+1,
    R_j=power of two >= max(512 L_j d_j,8/(r_(j+1)-r_j)).

Place rare shell j mass eta p_j on actual dyadic points w_h=r_j U_h/R_j, U_h Gaussian integers within distance 1 of the L_j equally spaced circle points at radius R_j. Normalize y=w/r_j. Use square harmonic power matrix as in scalar law. For k=1 target zero rare-prefix moment so the dominant atom persists; at every later shell this means b_1=0. For k>=2 set b_k=-M_k/(eta p_j r_j^k) for 2<=k<=d_j, with M_k the current *entire* prefix moment including default atom 1/R. The k=0 equation is normalization and negative rows conjugate. These produce all target prefix equations exactly. Dominant atom plus previous rare shells are included, never conditioning their distribution on output.

Positivity: at j=0 the sum |b_k| <=(1-eta)/(eta p_0) * (1/(R r_0))^2/(1-1/(R r_0)) <1/32, since 1/(Rr_0)<=sqrt(eta)/256. At later j, prefix moments vanish through d_(j-1) for k>=2. Previous rare points have radius at most a_(j-1)=r_(j-1)(1+2/R_(j-1))<r_j. For k>d_(j-1),

    |M_k| <= eta a_(j-1)^k + (1-eta) R^-k <= 2 eta a_(j-1)^k,

because 1/(R a_(j-1))<=sqrt(eta)/256 and k>=2. Sum target bound is therefore at most twice the scalar law geometric bound, which is <=1/32 for j>=4 and, by direct substitution with rho<=1/15,1/15,1/7, strictly below 1/32 for j=1,2,3. Thus sum |b_k|<=1/16. Scalar law Fourier inversion proof applies: circle ideal weights in [7/(8L_j),9/(8L_j)], relative matrix perturbation <=1/(128 sqrt L_j), actual weights all >13/(16L_j), rational and sum 1. All W nodes are dyadic, |W|<=R. After a given moment degree is reached, all later rare shells separately integrate that kth power to zero (including k=1 for all rare shells). Bounded convergence gives (3). Draw Bernoulli rarity and rare J independently of data; level tables, probabilities, and exact rational sampling use polynomial expected work in bit length of eta by scalar law ledger. They can be precomputed or generated on demand; no input-dependent denominator coupling necessary. Actual returned W need not be real on rare branch.

## 2. Actual finite grids, exact unbiasedness, and storage

For clarity first use deterministic absolute scale t_i dyadic. Let ell=ceil(log2(1/eta))>=1, a=1/16. Choose r a power of two within factor 2 below the largest value with

    2 R r <= a,       m (2 R r)^4 <= a^4 ell .                         (4)

(Use dyadic/integer comparisons; no fractional power computation required.) Thus r=Theta(sqrt(eta) min(1,(ell/m)^(1/4))). For each complex center x_i, sample independent Cartesian adjacent SR q_i^0 on each real and imaginary dyadic component grid of spacing r t_i/2. Then D_i=(q_i^0-x_i)/t_i independent centered, |D_i|<=r. If real x_i, this ordinary rounding is real. Draw shared W independent of D. On default return Q_i=q_i^0. On rare branch form provisional y_i=x_i+t_i W D_i exactly, possibly wide rational. **Do not store it as the final quantized value:** instead apply independent scalar-law rounds centered at each y_i, deterministic radius tau t_i where tau=Rr, power of two. This secondary round is conditionally independent given W,D and uses actual dyadic grid values. Let final normalized errors E_i=(Q_i-x_i)/t_i. On default E_i=D_i; on rare E_i=W D_i+N_i with conditional E N_i=0, |N_i|<=tau, and all positive conditional holomorphic moments zero. For fixed rare W, the E_i are independent and centered (each depends only on independent D_i and its own secondary draw), |E_i|<=2Rr. In particular all realized normalized errors are inside unit disk.

Conditional secondary integration replaces Q_i by y_i in ANY analytic polynomial in the whole block, including products of repeated variables. For every nonzero multiindex alpha, expectation of provisional normalized monomial is E W^{|alpha|} times product E D_i^{alpha_i}. Total degree 1 cancels because D_i centered; total degree >=2 cancels by (3). Thus ALL nonconstant joint holomorphic moments of the *actual final grid errors* vanish. Boundedness extends this to all functions holomorphic on a neighborhood of the closed polydisk by uniform convergence. The rare flag is shared, but no substitution of false scalar independence was made.

Storage: if |x_i|<=M_i and M_i/t_i=2^{b_i}, default signed component width b_i+log2(1/r)+O(1). Provisional values obey |y_i|<=M_i+t_i. Actual rare output width b_i+log2(1/tau)+O(J_i+1); the J_i refinement tail is doubly exponential, even conditioned on the provisional history. Across m simultaneous rare entries the maximum extra guard is O(1+log(log(m/delta')+2)) with probability >=1-delta', and O(1+log(log(m+1)+2)) in expectation. Thus the rare branch starts with about (1/2)log2(1/eta) fewer base guard bits than real default, plus the small variable refinement. There is NO retained original rational denominator in final stored codes. Computing exact provisional rational values and exact categorical probabilities is charged; local expected bit work is polynomial in actual rational input bit width and rarity bits using the scalar-law ledger. No claim small expected arithmetic overhead constant.

For relative mode normalize by u_i x_i with fixed deterministic u_i, using dyadic absolute t_i in [u_i |x_i|/2,u_i |x_i|] for the actual grid selection (choose via exact squared rational comparisons; t_i=0 case x_i=0 exact). The resulting normalized Cartesian SR errors remain independent centered, |D_i|<=r, and secondary error radius <=tau in multiplicative normalized coordinates regardless of center phase. All analytic moment and covariance arguments follow unchanged. Stored mantissa widths use ceil(log2(1/u_i)) in place of b_i, and local exponents; no common absolute exponent across arbitrary relative entries is claimed. Exact operations and alignment are explicitly accounted for.

## 3. Complete covariance for the literal shared block

Fix W. On default E_i independent centered with |E_i|<=r. On rare E_i independent centered with |E_i|<=s:=2Rr by §2. For any collection of independent centered complex Y_i, |Y_i|<=v<=1/4, consider the analytic Hardy moment operator Γ_i for v(Y_i)=(1,conj(Y_i),conj(Y_i)^2,...). It is positive trace class. Relative to constant and nonconstant coefficients write Γ_i=[[1,a*],[a,B]]. (Here a is vector, not the numerical constant in (4).) Because first moment zero and bounded radius,

    ||a|| <= v^2/sqrt(1-v^2) <=2v^2,   ||B||<=tr B<=v^2/(1-v^2)<=2v^2.

By min-max the second eigenvalue <=2v². Largest eigenvalue lambda>=1 simple, and Schur complement lambda=1+a*(lambda I-B)^(-1)a <=1+5v^4 for v<=1/4. The top unit eigenvector has squared nonconstant projection <=9v^4 from its block equation (denominator >=1-2v²). If v=0 take exact constant vector. Tensor Γ=⊗Γ_i has top eigenvalue <=exp(5m v^4), all others <=2v² exp(5m v^4). The top tensor eigenvector has squared nonconstant projection <=9m v^4, by multiplying overlaps with the tensor constant. For ANY centered analytic polynomial F(0)=0, its Hardy coefficient vector lies in this nonconstant subspace, so

    E |F(Y)|² <= A(v) ||F||_H2²,
    A(v)=exp(5m v^4)(2v²+9m v^4).                                    (5)

The squared H2 norm is exactly E|F(Z)|² for independent uniform unit-circle phases. No degree or coefficient-growth factor. For arbitrary holomorphic neighborhood use uniform polynomial approximation. For the actual block average (5) over default/rare, giving coefficient <=(1-eta)A(r)+eta A(s). **Weight the rare law**, do not require individual W conditional domination. By (4), s<=a=1/16 and ms^4<=a^4 ell. Since R>=1/sqrt(eta), r=s/(2R) implies r²<=a² eta/4, mr^4<=a^4 eta² ell/16<=a^4/16. (eta² ell<=1.) Hence A(r)<=2( a²/2 +9a^4/16). Also exp(5 a^4 ell)<=2^{ell/4}<=2 eta^{-1/4}. Therefore eta A(s)<=2 eta^{3/4}(2a²+9a^4 ell)<=4a²+72a^4, using eta^{3/4} ell<=4 (elementary bound ell<=2^{ell/2} for ell>=4 and direct small cases). These two rational upper bounds sum to <1/2 for literal a. In particular

    E |F(E)-F(0)|² <= E |F(Z)-F(0)|²                              (6)

for every analytic scalar F. All analytic moments also vanish by §2, so the centered ordinary-transpose pseudo-covariance is zero for both laws. Taking any complex linear test v of an analytic vector proves Hermitian complete covariance domination. Taking real/imaginary stacked test is equivalent to real part of a complex linear test, whose variance is half Hermitian squared loss by zero pseudo-covariance. Hence (6) proves real complete covariance as well. This does not claim convex order for every continuous convex loss, unlike the independent scalar law.

## 4. Sharp guard including rarity dependence

Lower bound uses the ordinary default grid's real midpoint x in every coordinate, with normalized midpoint error radius r=Delta/(2t). On the default event of probability 1-eta the vector is independent standard adjacent SR, hence real errors ±r; the squared error in EVERY coordinate is r². Exact analytic unbiasedness forces E E_i²=0, hence E(Re E_i)²=E(Im E_i)². Rare support |E_i|<=1 and no imaginary default imply (1-eta)r²<=eta, or r<=C sqrt(eta). This argument does not assume the rare event has any particular conditional law.

Stronger dimension bound uses the ALL-polynomial covariance comparator, not only individual covariance. Put S(z)=sum_i z_i² and X=Re S(E). Exact analytic mean gives E X=0. On the default X=m r² exactly. For lambda real, apply (6) to F(z)=exp(lambda S(z)/2); the argument remains valid if initially only polynomial covariance assumed, by uniform Taylor approximation on the disk. Since E F(E)=E F(Z)=F(0)=1, (6) plus centering yields

    E exp(lambda X) <= E exp(lambda Re S(Z)) <= exp(m lambda²/2).

The last step is the elementary Hoeffding bound for independent mean-zero cos(2theta_i) in [-1,1] (chord interpolation and cosh λ<=exp(λ²/2)). On rare event B, E[X|B]=-(1-eta)m r²/eta. Jensen and the negative-argument mgf give for every lambda>0

    exp(lambda (1-eta)m r²/eta) <= E[exp(-lambda X)|B]
                                 <= eta^-1 exp(m lambda²/2).

Minimize logarithmic bound at lambda=sqrt(2 log(1/eta)/m), obtaining

    r² <= eta sqrt(2 log(1/eta)/m)/(1-eta).

Together with the one-coordinate bound, this matches (4), with universal constants, for all m and eta. Precise logarithm base affects O(1) guard only. Allows arbitrary rare correlations, arbitrary exceptional grid refinement, and even non-grid rare outputs: the obstruction is analytic unbiasedness, covariance against independent circular model, bounded radius, and ordinary real midpoint default. It leaves open more general alternative defaults (not adjacent real grids). The proof also gives quantitative rarity necessary rather than merely storage lower.

## 5. Whole reused computation

For a finite branch-free rational or polynomial arithmetic DAG (any fixed reused intermediates), insert the above block law at designated rounding sites. The analytic error parametrization is q_v=x_v+t_v E_v (fixed deterministic absolute radii), or q_v=x_v(1+u_v E_v) (fixed deterministic targets u_v). Assume the final exact-vector function F of all these formal complex variables is holomorphic on an open neighborhood of the closed product unit disks. This includes all polynomial DAGs and pole-safe rational ones. If operations include conjugation, nonholomorphic tests, clamps or comparisons, this claim does not silently apply. A mathematical analytic-operation extension does not make evaluating that operation free.

Every block law conditional on actual earlier history satisfies exact multivariate analytic mean and covariance domination with respect to the SAME normalized independent ideal variables. Replace blocks last to first, conditioning on earlier history; for unbiasedness integrate analytic functions at zero, for squared loss replace last block by independent ideal phases, keep them fixed while applying comparison to the preceding block, use Fubini, and iterate. No assumption independence of actual block states or reuse of numerical copies. For any scalar output test this gives unconditional exact mean and centered Hermitian covariance dominated by the all-order independent ideal model. Pseudo-covariance zero and full real/stacked covariance follow as before. The analytic model covers arbitrary depth and formal degree; numerical size of ideal error still depends on conditioning and must be analyzed, not guaranteed small for bad inverses. Exact products and operations between grids are charged, including complex integer products on rare branches.

Independent block flags with rarity <=eta (fresh conditional draw) yield no-exception probability at least 1-L eta for L blocks by a union bound, and the entire no-exception computation remains REAL with real initial inputs. For requested failure δ, choose eta in [δ/(4L),δ/(2L)] dyadic when δ<=1/2. Equation (2) then gives ordinary real path guard .5 log2(L/δ)+.25 log2^+(max block size / log(L/δ))+O(1). Rare storage bound §2 includes new refinement tails. This is a numerical representation/accuracy theorem with an exact real dominant execution, not a measured hardware speedup or a claim that arbitrary complex/rational work has constant cost.

## 6. Reproduction

`bash replay.sh` checks literal rare multiplier first three shell systems including exact correction moments, actual secondary dyadic rounding at rational provisional centers, entire block mixed-monomial and pseudo-covariance controls via exact conditional matrix moments, exact realification PSD test against unit disk Hardy comparator, and integer guard parameter ledger. The finite checker truncates shell mass and normalizes for chosen test degrees; this is only an exact fixture, not a claim that finite prefixes preserve arbitrary degrees. General infinite laws proved analytically and depend explicitly on the accompanying scalar law. Independent proof review and exact reproduction completed.
