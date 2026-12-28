# Sharp higher-order linear-flattening potency: exact even orders and the sharp odd-order envelope

28 December 2026. **Theorem (complex tensor spaces).** Let d>=2 be the number of tensor factors, each of dimension n, and let Pi_d(n) denote the supremum of the potency
    Pot(L) = max_T rank L(T) / max_{x_1,...,x_d} rank L(x_1 tensor ... tensor x_d)
over nonzero linear matrix flattenings L of arbitrary finite output dimensions. Put m=floor(d/2) and
    N_d = 32 (m+1)^3 2^(d+2m).
For every integer n>=N_d:
* If d=2m, then Pi_d(n)=n^m **exactly**, attained by the ordinary balanced matricization.
* If d=2m+1 (m>=1), then
    (2n-2)n^(m-1) <= Pi_d(n) <= 2 n^(m+1)/(n+1).
  If n is odd, the upper bound is attained exactly.

Consequently for every fixed order d, the optimal leading constant is 1 for even d and 2 for odd d in units n^floor(d/2). The explicit threshold is sufficient, not claimed optimal; it also permits order growing slowly with log n. For arbitrary n there is a finite-dimensional probability linear-program upper bound described below. This is a result about the power of the entire linear matrix-flattening rank-certificate method, not an upper bound on the actual tensor or border rank. It implies a sharp leading obstruction for explicit high-order tensors using linear flattenings, independently of the size and coefficients of the output matrix. No ordinary MM exponent, numerical hardware, or nonlinear rank-method claim.

**Prior gate.** [Efremenko–Garg–Oliveira–Wigderson, arXiv:1710.09502](https://arxiv.org/abs/1710.09502) (2018), Theorems 1.1 and 4.4 supply the general fixed-order O_d(n^floor(d/2)) rank-method barrier; their order-three constant was subsequently sharpened by Garg et al. [Lovitz, arXiv:2610.08504v1](https://arxiv.org/html/2610.08504v1), Theorem 1.2 and Lemmas 4.1/4.2, gives the sharp order-three upper 2n-2+2/(n+1), exact for odd n, and the known lower 2n-2 for even n. We explicitly credit the determinant balancing and fourth-moment calculation from that work. [Mesawi, Dec17 2026, Barriers for Linear and Kronecker–Koszul Flattenings of 3-Tensors](https://www.alphaxiv.org/abs/2612.linear-kronecker-koszul-flattenings) extends the three-factor estimates to rectangles. Both 2026 comparators concern order three. The new mechanism is recognizing the normalized complementary purity moments for **arbitrary order** as the joint moments of an actual random subset, then exploiting the resulting full coefficient positivity and reciprocal-polynomial constraints. It proves exact even-order bounds rather than merely order-level big-O. Current arXiv/GitHub/2025–26 direct searches for higher-order flattening potency, exact rank-method barriers and parity leading constants found no equal-scope general-order result. Bounded prior search, not an exhaustive priority guarantee. The lower construction uses Lovitz/Landsberg and ordinary matrix flattenings; the novelty is the all-output-dimension upper.

## 1. Actual determinant normalization and fourth moment

Fix any L, let rho be its maximal pure-tensor image rank and let R be its maximal all-tensor image rank. Compress its outputs to an R-by-R minor invertible for a fixed T0. Write M_i, i in [n]^d, for the compressed coefficient matrices. As in Lovitz Lemma 4.1, maximize the absolute determinant at T0 over coefficient lists with sum_i ||M_i||_F²<=R and with the pure-image rank bounded by rho. The feasible set is compact and contains a scaled invertible realization. At a maximizer, H=sum M_i M_i* and K=sum M_i* M_i are positive definite. Replace M_i by H^-1/2 M_i; this preserves every rank cap and gives squared coefficient norm R. Maximality gives det H>=1, while trace H<=R implies det H<=1 by AM-GM. Thus H=I. The right transformation gives K=I for the same maximizer. The resulting coefficient tensor V on factors P,Q,A_1,...,A_d has squared norm R, and the normalized pure state sigma=VV*/R (V viewed as a vector) has marginals sigma_P=I_R/R=sigma_Q. This proof works for arbitrary R and rho; the new bound controls the original ratio R/rho, without assuming the given map was balanced.

Let x_i be independent uniform complex unit-sphere vectors in dimension n and M be the matrix L(x_1 tensor ... tensor x_d) from the balanced coefficients. The first moment is E||M||_F²=R/n^d. Define w=V tensor conjugate(V), and for each factor D let J_D=Omega_D Omega_D*, Omega_D=sum_j e_j tensor e_j, acting on its two copies. For any subset U of factors set J_U=prod_(D in U) J_D, with identity on the others, and <J_U>=w*J_U w. Direct contraction across U shows
    <J_U> = R² tr(sigma_U²) = <J_(U^c)>.
In particular <J_P>=<J_Q>=R. The complex-sphere fourth moment is (I+J_A)/(n(n+1)) for conjugate(x) tensor x; it follows from the two possible Kronecker pairings. Using these independent moment factors in the four-scalar expansion of ||M||_(S_4)^4 gives precisely
    E||M||_(S_4)^4 = Lambda/[n^d(n+1)^d],
    Lambda = sum_(S subset [d]) <J_P J_S>.                    (1)
Here J_S multiplies the indicated physical factors. This is the general-order version of the direct Lovitz calculation: one pairing for each physical mode and the fixed matrix trace pairing on P, with no bound on R. For every pure input rank M<=rho, so
    (E||M||_F²)^2 <= E||M||_F^4 <= rho E||M||_(S_4)^4.
Substituting gives
    Pot(L)=R/rho <= [n^d/(n+1)^d] Lambda/R.                  (2)

## 2. A real subset law and a positive reciprocal polynomial

Complementarity in (1) yields
    Lambda/R = sum_S f_S,
    f_S=(<J_P J_S>+<J_Q J_S>)/(2R),   f_S=f_(S^c), f_empty=1.
This simultaneous positivity is stronger than treating the purities independently. Each J_A/n is a literal orthogonal projection: ||Omega_A||²=n. All these projections commute with each other and with the positive operator J_P+J_Q. The normalized functional
    E[X] = w*(J_P+J_Q) X w/(2R)
on their commuting algebra is positive and has value one at identity. Therefore the family of products of each projection or its complement is an actual probability distribution on subsets S of [d]. If B is a random subset of that law, then
    g_T=Pr[T subset B] = f_T/n^|T|.                         (3)
Indeed these joint inclusion moments follow by summing the products of projections. In particular g_T>=0 and the omitted subsets also have nonnegative probabilities; the proof uses the actual joint Gram state, not formal putative marginal values.

Let K=|B|, p_j=Pr[K=j]>=0, and set
    F(t)=sum_T f_T t^|T|=E(1+n t)^K.
This is a scalar polynomial of degree at most d, palindromic (F(t)=t^d F(1/t)) by complement equality, with F(0)=1. Thus
    P(x)=F((x-1)/n)=sum_(j=0)^d p_j x^j,  p_j>=0, P(1)=1.  (4)
By (2) potency is at most n^d/(n+1)^d times F(1). For ANY n, d one may maximize F(1) over coefficients p_j>=0, sum p_j=1, with the finite linear constraints in (4) that F be palindromic. This yields a rigorous finite-dimensional linear-program upper bound even without the sufficient threshold below. We do not assert that every feasible p comes from an actual flattening or that this LP is tight for all small n.

## 3. Exact extremal value of the reciprocal-polynomial problem for n sufficiently large

Write d=2m or 2m+1. Let b_i be the coefficient of t^i in F for 0<=i<=m and put u_i=b_i/n^i. By palindromicity, b_0=1 and b_i=b_(d-i). Introduce the unperturbed polynomial
    P_0(x)=sum_(i=0)^m u_i (x-1)^i.
The actual P in (4) is this plus
    sum_i u_i n^(2i-d) (x-1)^(d-i),                       (5)
where i runs from 0 to m-1 for even d and 0 to m for odd d. Every additional coefficient factor n^(2i-d) is at most 1/n. Define the vector
    z=(u_0,p_0,...,p_(m-1))^T=A_n u,
where p_j are the true coefficients of P in x. Let A_0 be the matrix for the same low-coefficient readout of P_0 instead. Its inverse is explicit: when z=(u_0,p_0,...,p_(m-1)) are the unperturbed coefficients, the missing degree-m coefficient is u_0-sum_(j<m)p_j because P_0(1)=u_0. Expanding x^j=(1+(x-1))^j yields
    u_i=binom(m,i)u_0+sum_(j<m)(binom(j,i)-binom(m,i))p_j.    (6)
Here binom(j,i)=0 for i>j. Consequently ||A_0^-1||_infty <= K0=(m+1)2^m, where the matrix infinity norm is maximum absolute row sum. From (5),
    ||A_n-A_0||_infty <= (m+1)2^d/n = E0.
Indeed every new coefficient of x^j is an integer binomial times n^(2i-d), with possible sign, and the first row is unchanged. For n>=N_d, delta=K0 E0<=1/2, so the Neumann inverse bound gives
    ||A_n^-1||_infty<=2 K0,
    ||A_n^-1-A_0^-1||_infty<=2 K0 delta.                   (7)

Normalize the objective by n^m for even d and by 2n^m for odd d. The resulting row vector v_n in the u coordinates has last entry one, and previous entries 2n^(i-m) in the even case or n^(i-m) in the odd case. Hence ||v_n-e_m^T||_1<=4/n for n>=2. Equations (6) and (7) give
    ||v_n A_n^-1 - (1,-1,...,-1)||_1
      <= 8K0/n+2 K0 delta
      <= 10 (m+1)^3 2^(d+2m)/n < 1/2.
All the coefficients of p_0,...,p_(m-1) in this exact objective are therefore strictly NEGATIVE. Since all p_j>=0 and u_0=1, the normalized objective is maximized at p_0=...=p_(m-1)=0 if such a feasible polynomial exists.

It does: the vanishing implies that F has the root -1/n with multiplicity at least m. Palindromicity implies the reciprocal root -n has the same multiplicity (distinct for n>1). For even d=2m the only such reciprocal polynomial with F(0)=1 is
    F_*(t)=[(1+n t)(1+t/n)]^m.
For odd d=2m+1 the remaining degree-one factor must be 1+t. These polynomials are feasible in (4): in x coordinates they equal x^m [1+(x-1)/n²]^m, times [1+(x-1)/n] for odd d. Each factor has nonnegative coefficients and value one at x=1. Thus this is the exact LP maximum for n>=N_d. It equals
    F_*(1)=(n+1)^(2m)/n^m                 (even),
           2(n+1)^(2m)/n^m                (odd).
Equation (2) now gives the upper bounds n^m and 2n^(m+1)/(n+1). Unlike an asymptotic estimate of the moments, this is an exact finite-n proof with an explicit sufficient n depending only on the tensor order. The proof does not claim optimality of the threshold or extrapolate to small n at large order.

## 4. Matching witnesses and scope

For d=2m the usual matricization across any m-versus-m partition has pure image rank one and some full-rank image n^m (e.g. identity after grouping), so the upper is attained.

For d=2m+1 choose three factors and Lovitz's optimal odd-n central Koszul flattening from Theorem 1.2 of 2610.08504v1, of potency n binom(n,(n-1)/2)/binom(n-1,(n-1)/2)=2n²/(n+1). For even n use the cited Landsberg even lower 2n-2. On the other 2m-2 factors use ordinary balanced matricization of potency n^(m-1). The tensor product of the two linear maps is again a linear matrix flattening on the disjoint set of d factors. For every d-fold pure input its image is the Kronecker product of the two pure images, so the maximal pure rank is the PRODUCT of the corresponding maxima. The tensor product of tensors witnessing the two all-image ranks gives their product rank exactly. Therefore the claimed odd-order lower is realized. For even n the upper-lower discrepancy is explicitly bounded, and we do not claim exact potency there.

The odd-order leading constant follows, since both bounds divided by n^m tend to two. The even-order value is already exactly n^m whenever n>=N_d. The threshold is of size 2^O(d), so these conclusions remain valid on the stated joint dimension/order range; no fixed-small-n growing-order optimum is inferred. A linear flattening certificate on geometric border rank comes from its rank sublevel closedness, so the same potency ceilings apply to every lower bound via that specified method, not to all border-rank methods.

## Reproduction

The exact verifier uses integer or Gaussian-integer sparse coefficient tensors with exact maximally mixed P,Q marginals, literal subset purity/complement identities, full Mobius inversion to actual subset probabilities, a direct four-term Wick contraction check, exact rational low-coefficient matrix inverses and dual-negativity/threshold controls, literal extremal polynomial coefficients, and small odd central Koszul witness ranks modulo a good prime. The unit-sphere identity and determinant balancing are mathematical arguments, not empirical approximations. The exact test cases are finite and do not replace the proof. Execute bash replay.sh with a standard Python 3 interpreter.
