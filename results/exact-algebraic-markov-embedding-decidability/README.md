# Exact algebraic Markov embedding in all dimensions

28 December 2026. **Theorem, conditional only on the complex Schanuel theorem stated in OpenAI's December 2026 primary manuscript.** Given a real algebraic row-stochastic matrix M of arbitrary order, one can decide whether there exists a real rate matrix Q with exp(Q)=M. There is no simple-spectrum, diagonalizability, strict feasibility, separation or approximation promise. The complete set of generators has an effective semialgebraic description over a computable ordered field of logarithmic constants. The algorithm also decides the existence of generators satisfying supplied semialgebraic constraints with real algebraic coefficients, uniqueness and finiteness, and recovers a sample generator when one exists, described by real algebraic equations and isolating intervals over that field. All decisions concern the exact input, including points on the boundary of embeddability.

This is an exact decidability theorem for classical finite-state, time-homogeneous Markov embedding, not a polynomial-time claim or an approximate stochastic inversion method.

## 0. Prior and dependency

Elfving's 1937 interpolation problem asks whether a transition matrix is exp(Q) for a rate matrix Q. Casanellas, Fernandez-Sanchez and Roca-Lacostena, [The embedding problem for Markov matrices](https://arxiv.org/abs/2005.00818), Theorem 4.4 and Section 5, treat arbitrary order with distinct eigenvalues and all matrices of order four. Baake and Sumner, [Embedding of Markov matrices for d <= 4](https://doi.org/10.1007/s00285-024-02112-w), give a low-dimensional account and emphasize the continuum of real logarithms in the case of repeated Jordan blocks. Their Fact 2.6 credits Culver's real logarithm criterion.

Cubitt, Eisert and Wolf, [The complexity of relating quantum channels to master equations](https://arxiv.org/pdf/0908.2128v2), Section 6, establish complexity-theoretic classical embedding results for the weak-membership formulation (their Problem 31). Their discussion in Section 4.2 explicitly notes that the logarithm branch parameterization for nondegenerate channels breaks down at repeated Jordan blocks. Weak membership allows either answer close to the boundary; a decision on the exact input does not. We do not change their complexity lower bound.

The only transcendence-theoretic input is the complex Schanuel statement from Theorem 1 of OpenAI, [Schanuel's conjecture](https://github.com/openai/math/blob/main/preprints/Schanuels-conjecture-December-11-2026/build/main.tex), dated December 9 and released in December 2026. For a finite complex tuple z it states

    trdeg_Q Q(z_1,...,z_s, exp(z_1),...,exp(z_s)) >= dim_Q span{z_1,...,z_s}.

We take this recent theorem as an input; we do not independently reprove its transcendence claim. The matrix reduction and sign algorithm below are proved here. Neither a general decision procedure for the real field with trigonometric functions nor an effective subspace theorem is needed. For the scalar equality routine, credit Richardson’s general exp-log constant decision method (1992–2007), as described in the current [FLINT exact zero-testing documentation](https://flintlib.org/doc/algorithms/exact/zero-testing.html), Dec 2026, Proposition 2 and its two terminating searches. Section 3 gives its simple algebraic-log specialization; the matrix reduction and all-dimensional exact embedding application are the distinct result here.

Current primary searches (arXiv, GitHub, 2025--26 publications and Hexagon) for exact classical Markov embeddability in arbitrary dimension, repeated/defective spectrum, semialgebraic generators and decidability with algebraic input found the exact small/generic cases and the weak-membership complexity theory above, but no equal-scope exact all-order decision algorithm. This is a bounded prior assessment.

## 1. Finite branch list from the physical rate constraints

The input M has exactly represented real algebraic entries. A rate matrix Q means Q_{ij}>=0 for i != j and Q 1=0. If M has a negative entry or fails the row-sum identity, no generator exists. These tests are algebraic. Below assume M is stochastic.

If det(M)<=0 or det(M)>1, the answer is no: any rate matrix has nonpositive trace, and det(exp(Q))=exp(tr(Q)). If det(M)=1, necessarily tr(Q)=0; the rate constraints give -tr(Q)=sum_{i != j} Q_{ij}, so Q=0 and the answer is yes exactly when M=I. These cases are handled directly, including any extra constraints.

For 0 < det(M) < 1 set b=-log(det(M)). Every admissible generator satisfies tr(Q)=-b, sum of its offdiagonal entries b, and

    ||Q||_infinity = max_i 2 sum_{j != i} Q_{ij} <= 2b.

Choose an ordinary positive integer H>2b using certified scalar log intervals. Every eigenvalue mu of Q has |mu|<H. For every nonzero algebraic eigenvalue lambda of M choose the principal scalar logarithm l_lambda=log|lambda|+i Arg(lambda), with Arg in (-pi,pi]. Every complex number mu with exp(mu)=lambda, |mu|<H belongs to the explicit finite list

    L_lambda = { l_lambda+2 pi i k : k integer, -H-1 <= k <= H+1 }.

This overestimates the required k range, since |2 pi k|<=H+pi. Distinct indices give distinct complex numbers even for negative lambda or repeated eigenvalues. All listed constants are specified logarithms of algebraic numbers. For rational input whose numerators and denominators have at most B bits, a common denominator for all entries is at most 2^(n^2 B), so a positive determinant is at least 2^(-n^3 B); a polynomial-size integer H=O(n^3 B+1) suffices. We make no polynomial bit-time claim for the decision on the resulting feasible sets.

## 2. Remove the known nilpotent part before testing the branches

Work over C for the proof, and construct all algebraic data exactly. Write P_lambda for the algebraic primary spectral projector of M onto its full generalized eigenspace V_lambda. Obtain these by polynomial Chinese remaindering on the distinct factors (x-lambda)^n of a characteristic-annihilating polynomial. They sum to I, commute with M and are pairwise algebraically orthogonal. No choice from an approximate eigendecomposition is used.

On V_lambda put N_lambda=M/lambda-I, which is nilpotent of index at most n, and define the full algebraic matrix

    L0 = sum_lambda sum_{j=1}^{n-1} (-1)^(j+1) (M/lambda-I)^j P_lambda/j.

L0 is real because conjugate eigenspaces and coefficients pair, and real eigenvalues have real coefficients. The identity

    exp(L0)|_{V_lambda} = M|_{V_lambda}/lambda                         (1)

holds exactly by the formal power-series identities modulo degree n; nilpotence makes them finite.

If exp(Q)=M, Q commutes with M, hence with L0 and all P_lambda. Write S=Q-L0. On V_lambda, (1) gives exp(S)=lambda I. This forces S|_{V_lambda} to be diagonalizable. Indeed, on any Jordan block mu I+N of S we have exp(mu)=lambda, so exp(N)=I; but exp(N)-I=N U(N), with U(0)=1 and U(N) invertible. Therefore N=0. The eigenvalues of S|_{V_lambda} are those of Q|_{V_lambda}: each eigenspace of the diagonalizable S is L0-invariant, and adding a nilpotent to its scalar restriction does not change its eigenvalue.

Let F_lambda(x)=product_{mu in L_lambda} (x-mu). Every admissible Q satisfies the polynomial matrix equations

    QM=MQ,
    F_lambda(Q-L0) P_lambda = 0       for every distinct lambda.        (2)

Conversely suppose a real Q satisfies (2) and the rate constraints. Since F_lambda has simple roots, (2) makes S|_{V_lambda} diagonalizable with eigenvalues in L_lambda; exp(S)|_{V_lambda}=lambda I. It commutes with L0, so exp(Q)|_{V_lambda}=exp(S) exp(L0)|_{V_lambda}=M|_{V_lambda}. Summing the primary spaces gives the exact physical identity exp(Q)=M. The finite branch list has discarded no generator, and the extra solutions allowed by a larger list would still be exact generators by the converse. There is no assumption that Q itself must be diagonalizable.

All matrix coefficients in (2) are algebraic or polynomial expressions in the scalars l_lambda and 2 pi i. Splitting into real and imaginary parts makes them ordinary polynomial equations in n^2 real unknowns with real coefficients in the field generated by real algebraic numbers, Re(l_lambda), Im(l_lambda), and pi. Adding the linear rate inequalities, and any supplied semialgebraic constraints on Q with real algebraic coefficients, defines exactly the desired physical set. The exact branch test is a single polynomial system; there is no need to enumerate multiplicity partitions or choose a similarity transformation in a repeated eigenspace. The full generator set is closed and bounded in the entry variables.

## 3. Effective exact signs of the logarithmic coefficient field

We now prove the termination step that is absent if a semialgebraic test simply treats transcendental coefficients as exact real oracles. Let z=(z_1,...,z_s) be finitely many specified computable logarithms of nonzero complex algebraic numbers. Include their conjugates and the loop 2 pi i (a logarithm of 1). In particular all Re/Im logarithmic constants used above are algebraic-linear combinations of entries of z; pi is one as well.

For each m in Z^s, the relation m^T z=0 is decidable **without** Schanuel:

* Compute the algebraic product prod_j exp(z_j)^(m_j) exactly. If it is not 1, the relation is false.
* Otherwise m^T z is an integral multiple of 2 pi i. Compute a certified interval for Im(m^T z)/(2 pi) of width less than 1/2; it determines the unique possible integer, and the relation holds exactly when this integer is zero.

All scalar logarithms here have known branches. Their real and imaginary parts can be enclosed by rational intervals of arbitrarily small width using elementary log and angle series with interval arithmetic, with branch decisions at negative real roots made by exact algebraic comparisons. Algebraic endpoints and coefficients themselves have standard exact number-field arithmetic and certified intervals.

For a polynomial P with algebraic complex coefficients, consider whether P(z)=0. Let R be the rational space of linear relations on z. Under the complex Schanuel statement, a rational basis of the span of z is algebraically independent over the algebraic numbers: the exponentials of those basis entries are algebraic, since one may choose the basis from the original entries. Thus the vanishing ideal of z over the algebraic numbers is exactly the ideal generated by the linear equations m^T X=0 for m in R. In detail, choose independent entries as coordinates, express every other entry by its rational coordinates, and substitute. The resulting polynomial in the independent coordinates vanishes precisely when it is the zero polynomial. This is the ordinary kernel description of a linear substitution, so a finite rational relation basis suffices.

There is no need to know in advance that a relation basis has been fully found. Run two searches in parallel:

1. Refine certified intervals for the complex P(z), until the interval excludes zero.
2. Enumerate integer vectors m, decide each relation by the exponent-product and winding test, and accumulate all true relations by exact rational row reduction. At each increase of rational span, substitute the discovered linear relations into P and test symbolically whether the resulting polynomial is identically zero over the algebraic numbers; also do this initially with no relations.

A nonzero value terminates the first search. A zero value terminates the second search, because the finite true relation basis eventually appears and Schanuel supplies the claimed ideal equality. No false zero certificate can be produced: substitution uses only true relations. Hence this is an effective equality test for any polynomial in these specified logarithms. For real-valued P(z), the first search also determines its sign whenever nonzero, and the second establishes the exact zero case. For rational expressions, first test denominators, then numerator signs and denominator signs. This defines a computable ordered field K containing the needed real algebraic and real logarithmic expressions; its presentation needs no a priori algebraic independence decision or precomputed multiplicative relation lattice.

The equality-or-sign termination above is the only use of Schanuel in the construction. All other reductions and interval rules hold unconditionally.

## 4. Decide and extract the complete physical generator set

Apply ordinary real-closed-field quantifier elimination to the formula from Section 2. Coefficients in K are presented by expressions with the exact field and sign operations from Section 3. Alternatively carry the finitely many log constants as free symbolic parameters, eliminate the real generator variables over the real algebraic field, then decide the resulting finite Boolean combination of polynomial signs at the actual constants by Section 3. Both procedures terminate. The formula is true exactly when the original algebraic M has a real rate generator satisfying the supplied constraints. Even an equality-only feasible boundary point is detected without tolerance.

A sample solution can be represented over the real closure of K by the usual real algebraic sample-point construction: root polynomials over K, exact root signs and isolating rational intervals, and finitely many coordinate expressions. A nonempty semialgebraic set over K has a point in its real closure. This follows by real-closed-field elementarity, or directly from semialgebraic cell decomposition. The ordered real closure used here is the one inside R determined by the actual real values of the coefficients, so evaluation gives an actual rate matrix, not a solution in a differently ordered field. Arbitrary requested numerical precision for a selected sample can subsequently be obtained by certified interval refinement.

Uniqueness is the exact first-order test that the set is nonempty and contains no two distinct Q. Finiteness and dimension can be computed by semialgebraic cell decomposition over this same effective real closure. If finite, its distinct real algebraic-over-K sample points give every generator. If infinite, a finite cell decomposition describes it; no finite list of logarithms is asserted. Additional model constraints are merely semialgebraic filters on this exact set.

This supplies a decision procedure on the whole exact algebraic input domain, including repeated positive or negative eigenvalues, nontrivial Jordan blocks, and feasible boundary points with zero rates. It is not a finite-precision complexity classification of input matrices whose entries are arbitrary real oracles, and does not claim that quantifier elimination is polynomial time.

## Reproduction

The fixture checks the algebraic matrix stages exactly, including actual primary projectors and commuting nilpotent logarithms for mixed repeated/defective spectra, exact branch polynomials and a failure on a nontrivial residual nilpotent, and literal rational stochastic examples with defective positive spectrum and repeated positive/negative eigenvalues. It also checks exact exponent-product and rational-winding cases and formal polynomial reductions by genuine integer-log relations. These finite controls test the matrix and symbolic logic, not the external transcendence theorem or a general real-closed-field implementation. Independent hostile proof reviews and exact coefficient replay passed (15,783 exact controls, byte-identical); run `bash replay.sh` with SymPy available.

