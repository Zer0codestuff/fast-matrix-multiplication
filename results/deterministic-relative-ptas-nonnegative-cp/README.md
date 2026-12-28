# A deterministic relative-error PTAS for nonnegative CP and symmetric nonnegative tensor approximation

28 December 2026. **Theorem.** Fix an order d>=2, target inner dimension k>=1, and rational 0<epsilon<1. For an explicitly given rational real tensor A, of arbitrary signs, there is a deterministic polynomial-bit-time algorithm (polynomial degree depending on d,k,epsilon) returning a literal nonnegative CP factorization B of at most k terms with

    ||A-B||_F² <= (1+epsilon) min_{nonnegative CP rank <=k}||A-Z||_F².

If A is symmetric, the same statement holds with the feasible class restricted to symmetric nonnegative terms sum_l lambda_l h_l^(tensor d), lambda_l>=0,h_l>=0. For d=2 these are ordinary NMF and symmetric NMF (H H^T). The output can be represented exactly by real algebraic factors; for strictly positive optimal loss it can alternatively use rational nonnegative factors (and rational nonnegative weights in the symmetric tensor case). There is no lower bound on the positive residual, no factor conditioning assumption, no separability, no positivity assumption on the input, no rank inflation, and zero optimum is detected exactly. The bit complexity is polynomial in the actual rational input size for fixed d,k,epsilon, not fixed-parameter tractability in k and epsilon. This is a true polynomial-time approximation scheme relative to the **optimal constrained error**, not to the total input Frobenius norm. In particular it is consistent with the recently proved strong NP-hardness of exact rank-two NMF and rules out no known ETH lower bound. We make no near-input claim.

Two mechanisms are essential: spectral compression of the **objective data only**, leaving the nonnegative output factors unconstrained by signed subspaces, followed by exact optimization over finitely many piecewise-linear response maps on the compressed mode features. For tied symmetric factors we use a range-restricted row KKT representation; independently replacing one tied factor would be invalid.

## 0. Direct prior and precise scope

* Arora--Ge--Kannan--Moitra, [Computing a Nonnegative Matrix Factorization -- Provably](https://arxiv.org/abs/1111.0952), Theorem 6.1: when a nonnegative rank-k approximation has error at most delta||A||_F, their approximate factorization has error O(delta^(1/2)k^(1/4))||A||_F. This is not a (1+epsilon)-relative guarantee to the optimal constrained loss. Their exact fixed-rank NMF and ETH results, and Moitra's [An Almost Optimal Algorithm for Computing Nonnegative Rank](https://doi.org/10.1137/140990840), are credited for zero loss and small polynomial-system ideas.
* Razenshteyn--Song--Woodruff, [Weighted Low Rank Approximations with Provable Guarantees](https://www.cs.cmu.edu/afs/cs/user/dwoodruf/www/rsw16.pdf), STOC 2016, §1.2: their nonnegative factor application is exact constrained agreement on the positive-weight support. The relative-error weighted low-rank theorem is not a guarantee of nonnegative factors at positive optimum. Their nonlinear sketch and small-system methods are prior work.
* Song--Woodruff--Zhong [1704.08246](https://arxiv.org/abs/1704.08246) and Mahankali--Woodruff--Zhang [2207.07417](https://arxiv.org/abs/2207.07417): relative CP approximation with ordinary signed output factors. Projection into a signed mode subspace, a standard approach in unconstrained tensor approximation, cannot simply be used for nonnegative output. Our spectral objective-transfer bound deliberately never projects a factor in the output.
* Qi--Comon--Lim [Semialgebraic Geometry of Nonnegative Tensor Rank](https://arxiv.org/abs/1601.05351) and [Uniqueness of Nonnegative Tensor Approximations](https://arxiv.org/abs/1410.8129) establish existence/geometric properties of nonnegative approximations; existence is not the algorithmic assertion here.
* Hu--Sun--Toh [Best Nonnegative Rank-One Approximations of Tensors](https://arxiv.org/abs/1810.13372) study hardness and polynomial relaxation of the nonnegative multilinear spherical maximization; the present relative *residual* guarantee is different from approximating the captured spectral maximum multiplicatively. Wang--Yuan [2610.32787](https://arxiv.org/abs/2610.32787), October 2026, exactly certify/minimize a supplied nonnegative decomposition; our input is explicit arbitrary data, not a supplied decomposition.
* Vandaele [2610.21874v1](https://arxiv.org/html/2610.21874v1), October 2026, general strong NP-hardness at rank two for ordinary and symmetric NMF, and concurrent general hardness by Colbrook in OpenProblemsInNLA. Their exact decision hardness is not a barrier to a PTAS whose degree depends on inverse epsilon. The present theorem does not claim an FPTAS or exact positive-optimum polynomial time at arbitrary rank.
* Standard finite-dimensional hyperplane arrangements, NNLS active supports, exact real algebraic number arithmetic, and fixed-variable existential quantifier elimination (Basu--Pollack--Roy, [Algorithms in Real Algebraic Geometry](https://link.springer.com/book/10.1007/978-3-662-05355-3)) are used as classical primitives. No new claim on these primitives is made.

Direct primary arXiv/GitHub/2025--26 searches before the proof for genuine relative-error NMF/NTF with fixed nonnegative inner dimension, exact low-rank input approximate NMF, and symmetric nonnegative CP approximation located the preceding comparators; we did not locate an equal-scope relative residual PTAS. This is a bounded novelty check, not an absence proof.

## 1. Spectral transfer without projecting any output factors

All norms/inner products are Euclidean. Write D for the optimal constrained squared loss. Both feasible classes admit minimizers. For ordinary nonnegative CP, normalize all but one factor of each nonzero term to Euclidean norm one; the remaining factor norm equals that term's Frobenius norm and is at most the whole product norm, by entrywise nonnegativity. Thus near-optimal terms have a bounded representation and a convergent subsequence; zero terms can be padded. For symmetric nonnegative CP, normalize each nonzero factor to entry sum one and keep its weight lambda; its Euclidean norm is at least 1/sqrt(n), so bounded product norm bounds each lambda by n^(d/2) times that norm. Compactness proves the assertion. This argument works for signed A too.

Choose

    r=k+ceil(10000 d(d+1)k/epsilon²).

For each mode j take the orthogonal projector P_j on a top-r left singular space of the physical unfolding A_(j), using the full mode space if its dimension is <=r. Singular-value ties can be resolved by any basis. For a symmetric tensor use the SAME P_j=P_0 in all modes: the left Gram matrices of the unfoldings are identical. Put P=tensor_j P_j and C=P A. In the symmetric case C is symmetric.

Define mutually orthogonal projectors

    E_j = (tensor_{i<j} P_i) tensor (I-P_j) tensor
          (tensor_{i>j} I),          I-P=sum_j E_j.

These are a literal telescoping identity (identity factors on subsequent modes). Each unfolding of every feasible Z has ordinary matrix rank at most k, and hence the squared tail of A_(j) after k singular values is <=D. Consequently

    ||A-C||_F² = sum_j ||E_j A||_F² <= d D,
    ||(E_j A)_(j)||_op <= sigma_(r+1)(A_(j)) <= sqrt(D/(r+1-k)),

where zero tails/missing singular values are padded by zero. The first inequality uses the projection onto the r left modes in each term, and the second uses contraction on the other modes. In particular, for EVERY feasible Z,

    |<A-C,Z>| = |sum_j <E_j A,E_j Z>|
      <= sum_j sigma_(r+1)(A_(j))*sqrt(k)||E_j Z||_F
      <= g sqrt(D) ||(I-P) Z||_F,       g=sqrt(kd/(r+1-k)).       (1)

Here (E_j Z)_(j) has rank at most k, by literal linear maps on its factors, so the trace/nuclear bound applies to each inner product. The projected factors in (1) are only a mathematical bound, never feasible candidates or output. The crucial quantity is the residual component norm ||(I-P)Z||_F, not the potentially enormous full norm of Z.

For the optimal original Z*, triangle inequality gives ||(I-P)Z*||<=(sqrt(d)+1)sqrt(D). Expanding the physical residual yields

    ||A-Z||²=||A-C||²+||C-Z||²-2<A-C,Z>.

Let Z_c be an actual optimum of the SAME constrained class for signed C. Since its C-loss is at most that of Z*, we have

    ||C-Z_c||² <= ||C-Z*||²
      <= [1+2g(sqrt(d)+1)]D - ||A-C||².

Thus ||(I-P)Z_c||<=||C-Z_c||<=2sqrt(D), by the chosen r. Combining the last two displays and (1) gives

    ||A-Z_c||² <= [1+2g(sqrt(d)+3)]D <= (1+epsilon/4)D.          (2)

The final numeric inequality holds for all d>=2 and epsilon<1, with ample slack. All statements apply also at D=0: every mode unfolding then has rank <=k<=r so C=A, and exact zero factorization is retained. The physical problem may have a huge leading component or extremely small positive optimum; no division by it appears in the spectral transfer.

## 2. A finite piecewise-linear decoder for the exact compressed problem

Let each mode unfolding C_(j) have a fixed explicit rank factorization L_j R_j^T of width at most r, over the reals (possibly signed). Thus for any bank W of vectors indexed by the other modes, C_(j) W=L_j (R_j^T W). The row feature ell_i in L_j has dimension <=r.

First consider the ordinary nonnegative CP class. At a fixed global optimum, hold all factors except the mode-j bank F_j of size n_j by k fixed. The other fixed factors form a length-k column bank W whose columns are their actual tensor products. In this unfolding the problem in F_j is precisely

    min_{F_j>=0} ||C_(j)- F_j W^T||².

Each row independently minimizes a nonnegative least-squares objective. Put G=W^T W (a PSD k by k matrix) and b_i=W^T R_j ell_i, viewing ell_i as a column. Then a row x solves the convex quadratic x^T G x-2 b_i^T x on x>=0. A minimizing cone projection can be represented with independent active generators (eliminate linear dependencies in a nonnegative representation until its positive-support columns of W are independent). Therefore some support S with G_SS invertible (or the empty support) supplies an optimum x on the actual physical row via the linear template

    x_S=(G_SS)^(-1) (b_i)_S,   x_{S^c}=0.

For a fixed W, exclude dependent supports and test each remaining template by the literal linear inequalities x_S>=0 and KKT conditions Gx-b_i>=0 with equality on S. They are at most 3k affine linear tests of the feature ell_i. The empty support has x=0 and the same tests. Select the lexicographically first valid support; this gives a common piecewise-linear response map on the finite actual features and a feasible row-wise exact optimum.

Starting with one global optimal tuple for C, perform this exact canonical replacement in mode 1, then mode 2, through mode d. Every replacement preserves global optimal loss since it minimizes a block containing the current optimizer. At the end, each physical factor has been obtained from a bank of at most 2^k linear templates, with a label chosen for each feature by at most 3k tests per support. The bank/test coefficients for earlier modes need not describe the NNLS response to the *final* other factors. This is not an alternating convergence argument; we only use the existence of a globally optimal tuple with every factor possessing some such map. We allow all these maps independently in the subsequent search.

### Tied symmetric nonnegative CP factors

For the symmetric problem independently replacing one mode is not legal. Instead write its global optimum as sum_l lambda_l h_l^(tensor d), with each lambda_l>0 and nonnegative h_l of entry sum one; zero-weight terms are omitted (enumerate active count at most k). If the optimum is the zero product the zero candidate suffices. Put y_l=sqrt(lambda_l) h_l and write Y for the bank of these physical columns. When varying Y with fixed positive lambda and each column sum sqrt(lambda_l), the product is

    B(Y)=sum_l lambda_l^(1-d/2) y_l^(tensor d).

Its mode-1 unfolding equals Y W^T with the fixed-at-this-point column bank W whose columns are sqrt(lambda_l) h_l^(tensor(d-1)). Let G=W^T W. The gradient of the squared residual to symmetric C with respect to the actual Y at that point is

    2d (Y G - C_(1) W).

This follows by differentiating each of the d identical positions, whose contributions agree because C and B are symmetric. At the global constrained optimum fixing lambda, each column is on its fixed-sum nonnegative simplex. Transferring a small amount between two positive entries and from a positive entry to a zero one gives ordinary KKT multipliers a_l shared across all rows: writing x_i for the row of Y as a column, and b_i=W^T R_1 ell_i - a for the affine feature response, we have

    x_i>=0,   Gx_i-b_i>=0,   (x_i)_l(Gx_i-b_i)_l=0.

The normalization by sqrt(lambda) is important: every actual row also belongs to range(G). In fact if Gz=0 then Wz=0. Contract that literal relation along d-2 slots with the all-ones vector (each h_l has entry sum one), obtaining Yz=0. Thus ker G is contained in ker Y and all rows Y lie in range G. This also covers d=2 (no contraction). This property might fail for a naive unweighted power bank and unnormalized factors.

For any actual support S of x_i, G_SS x_S=(b_i)_S. If z_S belongs to ker G_SS, its extension by zero is in ker G by PSD, and is orthogonal to the actual row in range G. It follows that even if G_SS is singular, x_S is its minimum-Euclidean-norm solution, namely the linear template

    x_S=G_SS^+ (b_i)_S,       x_{S^c}=0.

Enumerate every support (including dependent ones), and test the padded x by linear conditions: nonnegativity, the KKT inequalities and zero equalities on S, and x in range G (use any fixed linear matrix with kernel range G). These are at most 4k affine linear tests if we use a projector onto ker G for the range test. At least the actual support passes. Any passing x is a minimizer of the convex row quadratic on the nonnegative orthant, and is in range G. Two such minimizers x,x' must differ by an element of ker G: along their midpoint the quadratic objective drops by (x-x')^T G(x-x')/4 unless it is zero. Since both are in range G they must coincide. Thus the lexicographically first passing template returns the actual optimum row, not a replacement that would perturb the tied factor Gram. Division of the l-th column by the fixed positive sqrt(lambda_l) now shows that the original normalized h_i rows themselves admit the same type of affine templates. The normalized weights and the affine constants are allowed as unknown parameters in the search; we never need to compute these multipliers from the input in advance.

## 3. Exact enumeration of sign-cell labelings and global optimization

Here is a literal polynomial-time enumeration of all row-label assignments of the type just proved; no enumeration over every combination of n_j row labels is used.

For a single unknown affine scalar test on the fixed feature points ell_i, use their augmented coordinates tilde ell_i=(ell_i,1) of dimension at most r+1. Its sign patterns are exactly the cells, including all boundary faces, of the arrangement of n_j homogeneous hyperplanes w^T tilde ell_i=0 in coefficient space. There are n_j^{O(r+1)} sign patterns (the standard hyperplane face count, obtained also by induction on the number of hyperplanes). Enumerate them incrementally: append a sign in {-1,0,1} for the next point and retain it if the finite tested linear system has a solution. Replace all strict positive/negative inequalities by >=1/<=-1 simultaneously, which is equivalent because one may scale the homogeneous unknown coefficient vector; equalities are unchanged. Linear feasibility in fixed dimension over exact real algebraic data is a polynomial-bit primitive. If there are no strict signs, the equality system is handled directly. Store only realizable patterns; this handles repeated points, zero tests and all ties.

For each support, enumerate independently the patterns of at most 4k scalar tests. For ordinary factors also enumerate which supports are enabled, a parameter-only finite choice. Thus there are (1+n_j)^{O((r+1) k 2^k)} choices of combined test patterns for mode j. For each, the label of each row is determined by the first enabled support satisfying the required signs (equalities literally zero, inequalities include zero). Discard choices with no valid label at a row. The real optimizer's tests occur in this enumeration. We have relaxed any dependence among the test coefficients, which is safe: the tests merely determine a label assignment; we now optimize only over actual nonnegative physical factors.

For any resulting ordinary tuple of label assignments, introduce one bank of unknown affine coefficient vectors per mode/support/output column, giving at most d*2^k*k*(r+1) scalar variables. Each actual factor entry is the appropriate template value on its labeled feature row. Require all actual factor entries nonnegative as linear inequalities. Then every feasible point in this small-variable problem gives an actual nonnegative k-term CP tensor, no other conditions necessary. Some enumerated assignment admits the exact minimizer of C, by Section 2.

For the symmetric class use one common bank of unknown affine templates with its chosen row labels; require all actual physical h_l nonnegative, their entry sums one, and introduce nonnegative weight variables lambda_l (at most k of them). Optimize the actual symmetric tensor sum lambda_l h_l^(tensor d). Enumerate the active count from one through k, and include the zero tensor. Again every feasible point is an actual symmetric nonnegative CP tensor, and some assignment contains an exact compressed minimizer. No independent copies of tied factors are introduced.

In both problems we may now minimize the **original** squared residual F_A, not merely that to C, on each enumerated feasible family. Each factor is linear in the unknown template coefficients; the physical CP objective is a polynomial of degree at most 2d for the ordinary class and 2d+2 for the weighted symmetric class. Its coefficients can be calculated from actual feature rows and the explicit input by expanding the polynomial in a parameter-bounded number of variables. There are at most polynomially many arithmetic operations for fixed d,k,r. Quantifier elimination on exists variables satisfying the nonnegativity constraints and F_A<t determines the exact infimum over that family as a real algebraic number, or returns empty. Take the least such infimum across families, denoted D'. All candidates are feasible so D'>=D, and by (2), D'<=(1+epsilon/4)D (use <= if equality). For D'=0, test F_A=0 and sample an exact algebraic feasible point; such a point exists in some enumerated family because C=A and a global zero optimum has a template representation. For positive D', select a rational t with

    (1+epsilon/8) D' < t < (1+epsilon/4)D',

and sample a feasible algebraic point in the corresponding strict sublevel family. This yields F_A<t<=(1+epsilon/4)^2 D<=(1+epsilon)D. All claimed inequalities refer to the literal physical product.

For positive loss one can also output rational nonnegative factors without relying on strict interior of the template parameter polyhedron: after obtaining exact algebraic physical factors with strict objective slack, approximate each nonnegative factor by nonnegative rationals in the physical coordinate space, and each weight by a nonnegative rational. In the symmetric case the SAME rounded factors appear in all modes (normalize their column sums rationally if required). Continuity preserves the strict residual slack at a sufficiently fine polynomial-bit grid, as justified below. Zero optimum uses exact algebraic factors; rational exact factors are not promised.

## 4. Polynomial-bit implementation of the spectral features and small optimizers

The input A has explicit rational dimensions/entries. Clear a common denominator if desired, costing at most the total input bit length. Since the relative squared loss scales by a common scalar squared and all feasible classes are cones, undo the scale on one factor (ordinary CP) or on the symmetric weights. For fixed r, d the exact top spectral feature bank is obtainable over real algebraic coefficients in polynomial bit time without any uniform gap or precision assumption:

For each mode compute the actual rational Gram A_(j) A_(j)^T, its characteristic polynomial, and isolate its distinct real roots with multiplicities (univariate rational polynomial arithmetic/root isolation). Select the r top eigenvectors by selecting positive eigenvalues in descending order, using all needed eigenvectors in a repeated eigenspace and arbitrary independent ones if the last multiplicity is cut; the null subspace may be omitted. For a selected root alpha, exact linear algebra over Q(alpha) gives a basis of the nullspace of Gram-alpha I by independent minors and elimination. The orthogonal projector onto any chosen column bank T in that eigenspace is T(T^T T)^(-1)T^T, avoiding normalized square roots. Different eigenvalues' eigenspaces are orthogonal. Their projector sum is the desired P_j; use I directly when the whole mode dimension is small. If the selected rank is zero then A is zero and trivial. This procedure yields the actual top singular space even with repeated or extremely close values.

There are at most dr selected algebraic roots, each of degree at most its Gram dimension. Their compositum degree is at most the product of those degrees, polynomial for fixed d,r. Their coefficient/log-height, eigenvector minor expressions and subsequent Gram/projector arithmetic have polynomial bit bounds (determinants of polynomial-size rational/root-polynomial matrices and the fixed-number algebraic field extension). Standard exact algebraic-number arithmetic, root isolation and real sign determination therefore all have polynomial bit complexity. Equivalently, one can retain the constantly many selected eigenvalue roots as extra variables with their isolating intervals and polynomial equations, and represent projector entries by rational functions with nonzero known denominators obtained from independent Gram minors. Their degrees and heights are polynomial and the number of extra variables constant. Form C by applying the actual mode projectors, and exact rank-factor its unfoldings into L_j R_j^T by ordinary independent row/column coordinates. All arithmetic here is classical polynomial bit time; no fast or strongly polynomial eigenalgorithm is claimed.

The arrangement-feasibility and polynomial-optimization steps of §3 use these exact algebraic coefficients (or the equivalent constant extra root variables). The number of variables is parameter-bounded; the number of linear constraints is polynomial in the input dimensions and the objective polynomial degree is fixed before lifting algebraic coefficients. Standard fixed-variable real quantifier elimination and exact semialgebraic sample point algorithms have time polynomial in the number, degree and bit length of the input polynomials at fixed variable count. Their univariate output degrees and coefficient bit lengths are accordingly polynomial. This gives comparing D' exactly, zero testing and extracting physical factors, and choosing a rational t in the stated positive interval (root isolation and separation), using only polynomial bit time. The algebraic solution chosen at F_A<t has strict nonzero algebraic slack t-F_A, hence slack at least 2^(-poly(input length)) by the same output degree/height bounds. Physical factor entries, their magnitudes, and the Lipschitz bound of the fixed-degree physical loss on a unit-radius coordinate box around them likewise are at most 2^(poly(input length)); this follows directly from sums of products and the returned algebraic heights. Rounding each factor to a nonnegative rational grid fine enough relative to the slack therefore costs only polynomial output bits. One may certify the rounded objective exactly and refine until F_A<t; all inequalities in this branch are strict.

All parts together have deterministic time input_length^{f(d,k,epsilon^-1)} for a fixed explicit parameter function exponent. This is a PTAS, not FPT-poly (the enumeration has parameter-dependent exponent). It is not a claim contradicting rank-two exact hardness; the latter also prevents an FPTAS on polynomially bounded integer inputs with inverse-polynomial objective gaps unless P=NP.

## Reproduction

Exact fixtures check the physical disjoint tensor projection identities and trace-transfer guards; canonical NNLS support templates, feasibility and ties; actual low-rank feature reconstructions; symmetric weighted gradient and the ker G subset ker Y contraction, including rank-deficient repeated normalized columns; actual support pseudoinverse and unique range-restricted row responses, and exhaustive small linear sign-cell labelings. All checks use exact rational/algebraic arithmetic. The general theorem follows from the proof and standard fixed-variable algorithms, not finite numerical sampling or an exponential enumeration over ambient row choices. Independent hostile proof reviews and exact coefficient replay passed (1,650 exact controls, byte-identical); run `bash replay.sh` with SymPy available.
