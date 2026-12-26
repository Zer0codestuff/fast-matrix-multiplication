# Gap-free conditioning for the final nontrivial Krylov step of every normal matrix, and for Haar hyperplane compression

December 26, 2026. A second substantial normal-matrix regime of workshop [2602.05394v3 Problem3.5](https://arxiv.org/pdf/2602.05394v3), complementary to [gap-free all-unitary theorem](../unitary-krylov/README.md). Let A be ANY complex normal n-square matrix with s distinct spectral labels zeta_i, arbitrary geometry, multiplicities m_i, and no spectral separation or norm restriction (a scalar matrix is trivial). For the standard complex Gaussian start and its actual dimension-(s-1) Krylov Ritz compression (last nontrivial step before exact rank saturation), or the ordinary random complex Haar hyperplane compression of A (dimension n-1), the nontrivial reduced compression is diagonalizable with simple spectrum almost surely. With probability at least 1-delta each of these compressions, in its stipulated distribution, admits a genuine eigenbasis of condition

    C s² (s-1) (sum_i sqrt(m_i))/delta <= C n^4/delta.         (T)

The full Haar hyperplane compression also contains fixed orthogonal invariant blocks for repeated input eigenvalues; these need condition one. The bound is independent of every input eigenvalue gap, scale, and off-circle geometry. For s=2 the reduced compression is a scalar, and for s=1 there is no nontrivial step. At k=s the reduced full Krylov compression is normal and diagonalizable condition one. The general normal intermediate dimensions 1<k<s-1 remain open here; this is not a gap-free theorem for arbitrary nonnormal compressions. No unconditional quadratic expected pseudospectral area, numerical runtime, or ordinary MM claim.

**Prior gate:** the workshop Problem3.5 and Richard Peng nonnormal obstruction, Chen–Urschel numerical range, and Shah [2501.01418](https://arxiv.org/abs/2501.01418) Haar random compression pseudospectral results are credited as in the [unitary theorem](../unitary-krylov/README.md). Classical codimension-one compression secular polynomials and the relation to polynomial derivatives (equal weights) are not claimed new; [Malamud, Inverse spectral problem for normal matrices and the Gauss-Lucas theorem, 2004](https://arxiv.org/abs/math/0304158) and [Normal matrix compressions, Operators and Matrices 2013](https://files.ele-math.com/articles/oam-07-47.pdf) are classical structural comparators. December26 fresh arXiv/GitHub/2025–26 direct and keyword gates for normal random hyperplane and final Krylov eigenbasis conditioning did not reveal the same gap-free theorem. We use the audited omitted-value Koebe mechanism of the [unitary theorem](../unitary-krylov/README.md), but the new point is a direct secular normal-hyperplane left/right amplitude identity and the precise non-Haar reciprocal-barycentric random normal vector that occurs at the last Krylov step.

## 1. Literal normal-hyperplane secular model and projector identity

First let A=diag(zeta_i) on its s-dimensional distinct-label space. Let a hyperplane H=u^perp have unit normal u with all coordinates nonzero. Put w_i=|u_i|²; they may equivalently be any positive unnormalized weights y_i (common scale does not change the hyperplane). Let z be a nontrivial compressed eigenvalue. Jacobi's complementary-minor identity for zI-A gives the monic characteristic polynomial

    p_H(z)= (sum_i y_i prod_(j!=i)(z-zeta_j))/(sum_i y_i).

Its value at z=zeta_i is nonzero for positive y_i, so compressed roots are never actual input labels, without any separation promise. At a root the secular equation is

    f(z)=sum_i y_i/(z-zeta_i)=0.                            (1)

Generic simplicity: the discriminant of p_H is a rational function of the weights whose numerator is a nonzero polynomial. Put all weight on ONE input label before perturbing to strictly positive weights to get the product over the remaining distinct s-1 labels, showing nonzero. The absolutely continuous weight laws below imply simplicity almost surely.

For a simple root lambda, the physical right Ritz vector r and physical left Ritz vector l inside H satisfy (A-lambda)r = c u, and (A*-bar(lambda))l = d u (orthogonal projection kills only the complement). Thus their coordinates are proportional respectively to u_i/(zeta_i-lambda), u_i/(bar(zeta_i)-bar(lambda)). Their Euclidean condition number is EXACTLY

    c_lambda = [sum_i y_i/|lambda-zeta_i|²] / |sum_i y_i/(lambda-zeta_i)²|.

The numerator comes from the two equal squared coordinate-profile norms, the pairing denominator from the conjugate of one factor. The arbitrary common normalization of y cancels. Differentiating (1) at a simple root yields

    |partial_(y_i) lambda|=1/(|lambda-zeta_i| |sum_j y_j/(lambda-zeta_j)²|).

With pi_i=(y_i/|lambda-zeta_i|²)/(sum_j y_j/|lambda-zeta_j|²), we obtain the same relative derivative identity as in the [unitary theorem](../unitary-krylov/README.md) but now for completely arbitrary complex geometry:

    sum_i y_i |partial_(y_i) lambda| = c_lambda sum_i pi_i |lambda-zeta_i|
                                  >= c_lambda min_i |lambda-zeta_i|.       (2)

No radial/unitary property, left-right orthogonality approximation, or input gaps are used. This is the reason to handle a hyperplane rather than pretending an arbitrary lower-dimensional normal compression has the same left/right amplitude identity.

## 2. One-weight rational map and scaled-Gamma/reciprocal density

Fix all y_j except y_i=t. The secular equation is inverted by the explicit rational map

    t=R(z)=-(z-zeta_i) sum_(j!=i) y_j/(z-zeta_j).

Its degree at most s-1; it is nonconstant because every distinct j!=i is a pole with nonzero residue. The omitted-input-point complex analysis of the [unitary theorem, §§2–3](../unitary-krylov/README.md) applies literally: include all finite critical values of R, all finite R(zeta_j), and R(infinity) if finite in a conditional forbidden set of size O(s). This set depends ONLY on the other weights, not the actual t or the selected root. At t outside it the rational inverse branch through each simple root is holomorphic univalent on the disk of radius Delta_i(t)/2 with Delta_i(t) its distance to the finite forbidden points. It omits all input zeta_j and infinity. Koebe one-quarter theorem yields, simultaneously on all roots,

    |partial_(y_i)lambda| <= 8 min_j|lambda-zeta_j|/Delta_i(t).

Combine with (2) to cancel the nearest-input distance, giving max c_lambda <=8 sum_i y_i/Delta_i(y_i). As before, for u>=2, the event t/|t-w|>u for any fixed complex w forces t into a positive relative interval whose log-length is <=4/u; conditional on other weights, the density of log t is all that matters.

If y_i has law c_i X_i OR c_i/X_i, where X_i independent Gamma(m_i,1) and c_i any deterministic positive constants, log y_i is log X_i translated, or reflected and translated. Its density maximum is therefore <=C sqrt(m_i), uniformly over c_i, even if they are exponentially large or small. Consequently conditional union for t/Delta_i>u costs <=C s sqrt(m_i)/u, and full union across i at threshold u=T0/(8s) gives

    Pr(max c_lambda>T0) <= min(1,C s² sum_i sqrt(m_i)/T0).

The finite matrix eigenbasis with normalized right vectors has condition at most (s-1) max c_lambda, exactly as in the [unitary theorem](../unitary-krylov/README.md) §3. Choosing threshold yields (T). This is a genuine scale-free result on normal geometry; the branch omission theorem does not require the complex-weight or real-weight roots to be in the unit disk, only the finite omitted values.

## 3. The actual last Krylov normal and actual Haar hyperplane laws

For standard complex Gaussian b and the given normal A on n coordinates, reduce to one direction along its projection in each distinct eigenspace; almost surely this is a cyclic s-dimensional diagonal normal space, with coordinates beta_i (choose positive square root if desired) and independent x_i=|beta_i|²~Gamma(m_i,1). The degree-(s-2) Krylov bank has entries beta_i zeta_i^j for 0<=j<=s-2. Let P(z)=prod_i (z-zeta_i). By elementary Lagrange interpolation leading coefficient, for every j=0,...,s-2,

    sum_i zeta_i^j/P'(zeta_i)=0.

Therefore an actual orthogonal complement vector to the Krylov bank has entries

    u_i proportional to 1/(bar(beta_i) overline(P'(zeta_i))).

Indeed its inner product with each bank vector vanishes by the conjugate Lagrange identity. This vector is nonzero and the bank rank s-1 by Vandermonde, so this is precisely the final normal. Its positive squared weights, up to common normalization, are y_i=1/(x_i |P'(zeta_i)|²). They are independent scaled reciprocal Gammas with c_i=|P'(zeta_i)|^-2; c_i may have arbitrarily large numerical spread but the logarithmic density bound in §2 is exactly invariant to that. This is not a claim that the final Krylov hyperplane is Haar; the different law is explicitly handled.

For the ordinary Haar hyperplane in the original n coordinates, its unit normal can be taken from an independent standard complex Gaussian vector normalized. In each eigenspace, the subspace orthogonal to that normal component is invariant under A and present in the hyperplane; all these orthogonal blocks are exactly diagonal scalar matrices. The remaining reduced cyclic space consists of one direction per eigenspace and the codimension-one hyperplane orthogonal to the projected normal there. Its unnormalized squared weights are y_i=||component_i||², independent Gamma(m_i,1), and the preceding proof applies with c_i=1. The reduced nontrivial roots avoid input labels by §1, so there is no accidental collision with fixed invariant blocks; block concatenation of diagonalizers does not enlarge condition beyond the stated bound after scaling the reduced diagonalizer to balance its largest and smallest singulars around one. For s=1 every compression is scalar. No assumption of simple spectrum of A or generic conditioning of an unweighted Vandermonde.

The exact checker verifies the literal complementary projection polynomial/secular determinant, normal-hyperplane left and right amplitudes at exact complex rational roots, exact normalized derivative identity and rational inverse derivative, reciprocal barycentric Krylov complement, ordinary multiplicity-block decomposition, and the relative forbidden interval geometry inherited from the preceding proof. The probability/complex-analysis theorem is analytic, not inferred from exact finite fixtures.
