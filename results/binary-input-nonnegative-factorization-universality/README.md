# Binary-input universality in nonnegative low-rank approximation: Frobenius and convex power-Bregman objectives

28 December 2026. **Theorem.** A deterministic polynomial-size block compiler transfers bounded-data nonnegative matrix factorization optimization to binary data, preserving the actual inner dimension, with a known additive objective offset and arbitrarily prescribed inverse-polynomial additive accuracy. For squared Frobenius loss this holds for every target rank, with a uniform polynomial construction in the matrix dimensions, rank, and inverse error. For every fixed rank and fixed rational beta in [1,2], it also holds for the entire power-Bregman family described below, including generalized KL loss at beta=1. Symmetric NMF (actual nonnegative factor H H^T) is preserved. For symmetric data the binary output can be required to be symmetric with zero diagonal, i.e. literally a simple undirected graph adjacency matrix. In particular **globally optimal rank-two NMF and rank-two symmetric NMF of a binary simple-graph adjacency matrix are NP-hard**, answering the explicit binary-input question in Vandaele's October 2026 paper. The factors are real and nonnegative, not binary, GF(2), or Boolean-semiring factors. Numerical exact decision hardness is not a claim about a fixed multiplicative approximation factor or about PSD binary input (the latter is a very different restriction).

## 0. Direct prior and scope

* A. Vandaele, [Strong NP-Hardness of Rank-2 Nonnegative Matrix Factorization](https://arxiv.org/html/2610.21874v1), October 2026, Proposition 1, Lemma 4, Corollary 1 and Section 4. We import his bounded-integer symmetric completely-positive hard instances with an explicit inverse-polynomial normalized objective gap, including the actual symmetric factor witness. His last question in Section 4 explicitly asks about bounded-alphabet and binary data. We do not claim new hardness on arbitrary weighted input.
* Arora--Ge--Kannan--Moitra, [Computing a Nonnegative Matrix Factorization -- Provably](https://arxiv.org/abs/1111.0952), and Moitra, [An Almost Optimal Algorithm for Computing Nonnegative Rank](https://doi.org/10.1137/140990840), address exact factorization and rank as parameter; their conclusions differ from approximate optimization with positive residual.
* Gillis--Vavasis, [On the Complexity of Robust PCA and l1-Norm Low-Rank Matrix Approximation](https://arxiv.org/abs/1509.09236), uses Hadamard blocks to transfer hardness to a small signed alphabet for the componentwise l1 objective. The present compiler uses a finite-field two-coordinate adjacency bank at every desired density, handles the squared and convex Bregman objectives via actual block averaging and spectral discrepancy, and does not claim their l1 result.
* [Low Rank Approximation of Binary Matrices: Column Subset Selection and Generalizations](https://arxiv.org/abs/1511.01699), and [Parameterized Low-Rank Binary Matrix Approximation](https://arxiv.org/abs/1803.06102), give hardness and algorithms with binary/GF(2)/Boolean factor constraints. They are not the ordinary real nonnegative factor problem here.
* Direct arXiv/GitHub/2025--26 searches before the proof for binary-input real NMF rank-two hardness, spectral discrepancy blow-ups and NMF binary reductions found the preceding primary comparators and Vandaele's explicitly open binary question, but no equal-scope answer. Bounded prior assessment only.

## 1. An explicit deterministic binary bank at every density

Let q be a power of two, F the field of q elements, and L=q^2. Given any integer u in [0,q], choose any fixed subset S of F of size u. Rows and columns of an L by L matrix B_S are indexed by (x,y) and (z,w) in F^2; its entries are

    B_S[(x,y),(z,w)] = 1_{ y+w+xz belongs to S }.

Every row and column has exactly q*u ones, so its mean is alpha=u/q. It is symmetric under interchanging row and column labels. Put E_S=B_S-alpha J_L. Then

    ||E_S||_op <= q^(3/2).                                       (1)

Here is a direct proof valid for every S, without a probabilistic event. Apply the unitary additive-character Fourier transform in the second coordinate. On vectors of the form v(z,w)=g(z)chi(w)/sqrt(q), where chi is one of the q additive characters of F, the output is a vector of the form h(x)chi(y)/sqrt(q). Indeed F has characteristic two, so substituting e=y+w+xz gives

    h(x) = (sum_{e in S} chi(e)) sum_z chi(xz)g(z).

The trivial-character fiber is u J_q on g, and exactly equals the corresponding fiber of alpha J_L; all other fibers of J_L are zero. On a nontrivial character fiber the q by q matrix K[x,z]=chi(xz) satisfies K K* = q I, since the nonzero linear map z -> (x-x')z permutes F and a nontrivial character sums to zero. Therefore the norm on that fiber is sqrt(q)|sum_S chi| <= q^(3/2). Orthogonality of the fibers proves (1).

Given a rational m by n matrix A with entries in [0,1], choose u_ij=floor(q A_ij). Replace A_ij by the physical block B_{S_ij}, taking the same subset for the same u. The resulting binary mL by nL matrix B has block mean matrix C=(u_ij/q), and

    B = C tensor J_L + E,
    each block of E has zero entry sum,
    |E_ab| <= 1,
    ||E||_op <= sqrt(mn) q^(3/2),
    ||C-A||_max <= 1/q.                                          (2)

The block operator bound follows by Cauchy--Schwarz on the vector of the n input-block Euclidean norms and then summing the m output-block squared bounds. Every construction is explicit over F; an irreducible binary polynomial of degree log_2 q can be found by enumeration and modular Frobenius/gcd, polynomial time in q.

When A is symmetric, B is symmetric. If we require a simple graph, set every physical diagonal entry to zero. Recompute C as the actual block means; subtracting the removed diagonal changes E by minus a diagonal 0/1 matrix plus a block-diagonal matrix constant on each n diagonal block, with block mean at most 1/L. Both changes have norm at most one. Therefore in this case replace the last two norm bounds in (2) by

    ||E||_op <= sqrt(mn) q^(3/2)+2,
    ||C-A||_max <= 1/q+1/L,

and the zero block sums and entry bound still hold. The following proofs allow both versions.

## 2. Simultaneous rank-preserving Frobenius objective transfer for all ranks

Let Opt_k(A) be the infimum of squared Frobenius loss over actual ordinary nonnegative products U V of inner dimension at most k, or, for symmetric A, over H H^T with H nonnegative and k columns. The infimum is finite; the proof uses no attainment. All labels in one physical row or column block can be averaged by a nonnegative linear map. In particular if X=UV is a physical product, its block mean Y is the product of the mean rows of U and mean columns of V, of the same inner dimension. In the symmetric case the two averaging maps are transposes with the same divisor, so Y=Hbar Hbar^T. Conversely any feasible original Y lifts to a feasible block-constant physical Y tensor J_L. These are exact maps.

Define the exactly known variance

    V = ||B||_F^2 - L^2||C||_F^2
      = L^2 sum_ij C_ij(1-C_ij).

For X feasible with physical inner dimension k, expanding the squared loss gives

    ||B-X||_F^2 = V + ||C tensor J_L-X||_F^2 - 2<E,X>.             (3)

The centered data E has zero inner product with all block-constant matrices. Thus the original optimum at C lifts to loss V+L² Opt_k(C) by taking a sequence of feasible factors. For the lower bound it suffices to consider X with loss <=||B||_F², since X=0 is feasible and any worse competitor cannot lower the infimum. Such X satisfies ||X||_F<=2||B||_F<=2 sqrt(mn)L. Its ordinary rank is at most k, so the trace duality inequality gives

    |<E,X>| <= ||E||_op ||X||_* <= sqrt(k)||E||_op ||X||_F.

Orthogonal block averaging yields ||C tensor J_L-X||_F² >= L²||C-Y||_F² >= L² Opt_k(C). It follows from (2),(3) that

    Opt_k(C)-4 sqrt(k) mn q^(-1/2)-8 sqrt(kmn)/L
       <= (Opt_k(B)-V)/L² <= Opt_k(C).                            (4)

The last term can be omitted without diagonal deletion. Since both A,C have entries [0,1], their distances to the same feasible class are at most sqrt(mn) (zero is feasible), and the distances differ by at most ||A-C||_F by the triangle inequality. Hence

    |Opt_k(A)-Opt_k(C)| <= 2mn(1/q+1/L).

Choosing q as a power of two at least (100(1+k)mn/delta)^2, for any rational 0<delta<1, gives

    | (Opt_k(B)-V)/L² - Opt_k(A) | < delta.                       (5)

This is deterministic and polynomial in m,n,k,delta^-1 and the bit length of A; both dimensions mL,nL and the full binary input size are polynomial. The approximation output also transfers constructively: the block mean of any sufficiently accurate physical factor product gives original factors of the same inner dimension, by (3). No norm bounds on individual original/physical factors are needed.

## 3. Convex power-Bregman losses, including generalized KL

Fix a rational beta in [1,2] and fixed k>=1. For beta>1 define

    phi(t)=(t^beta-beta*t+beta-1)/(beta*(beta-1)), t>=0.

For beta=1 take phi(t)=t log t-t+1 with phi(0)=1. Let D(a,x)=phi(a)-phi(x)-phi'(x)(a-x) on a,x>=0, with its one-sided extended-real continuous-limit convention at x=0. At beta=2 this is half squared loss. At beta=1 it is generalized KL, with D(0,x)=x and D(a,0)=infinity for a>0. For positive x, D_x=(x-a)x^(beta-2), and D_xx=x^(beta-3)[(beta-1)x+(2-beta)a]>=0 for all 1<=beta<=2. Thus D is convex in its second argument, also at the extended endpoint. We write Opt(A) for sum of the actual D(A_ij,Y_ij) over either factor class.

Let Z=C tensor J_L and N=mn L² (number of physical entries). The literal algebraic identity for every strictly positive physical competitor is

    Dsum(B,X)=V_phi+Dsum(Z,X)-<E,phi'(X)> ,
    V_phi=sum_ab phi(B_ab)-L² sum_ij phi(C_ij).                   (6)

The matrix phi'(X) is entrywise derivative, not spectral calculus. Unlike X, it need not have low ordinary rank; we bound the discrepancy term without assuming a rank for this matrix.

First, the all-ones matrix is feasible for every k>=1 (both models). Since phi(1)=phi'(1)=0 and 0<=phi(a)<=1 for 0<=a<=1, its loss <=N. We may restrict to arbitrary feasible competitors with loss <=N+1. For beta>1, the explicit divergence at large x is

    D(a,x)=[a^beta+(beta-1)x^beta-beta*a*x^(beta-1)]/[beta*(beta-1)].

For x>=2 beta/(beta-1) it is at least x^beta/(2 beta). For beta=1, D(a,x)=a log(a/x)-a+x >= x-log x-2 for x>=1, using a log a>=-1. Thus in either case

    sum_ab X_ab^beta <= c_beta N,     max_ab X_ab <= c_beta N      (7)

with c_beta a fixed constant (beta=1 means sum X). Increasing c_beta covers N=1 and the +1 allowance.

Normalize each ordinary nonzero term U_:l V_l: so max U_:l=1; each V_lj then <=max X since all summands are nonnegative. Replace zero terms by zeros. In the symmetric case each H_il<=sqrt(max X) by the diagonal. Add a common small positive xi to every factor entry, preserving the actual inner dimension and symmetry. For a chosen 0<h<1, take

    xi=h/[4k(c_beta N+2)^2].

The product X' is entrywise >=X, has min entry >=xi², max <=c_beta N+1, and every increase X'−X <=h/(c_beta N+2). (Use the normalized bounds just stated and expand each product.) The derivative upper bound D_x(a,x)<=x^(beta-1) for x>0 implies that Dsum(B,X')<=Dsum(B,X)+h N, including finite endpoints by continuity. The same bound applies smoothing the original factors with N replaced by mn. Bound (7) for X' still holds after enlarging c_beta by a fixed constant. Smoothing thus changes infima only by an explicitly controllable additive amount; it never introduces an extra term.

Next, for beta>1, truncate the derivative above T=c'_beta/h, using the scalar bounded function g(x)=phi'(min(x,T)). For the actual X', the total absolute truncation error is at most

    sum_{X'_ab>T} [X'_ab^(beta-1)/(beta-1)]
       <= c_beta N/[(beta-1)T] <= h N

by (7), with c'_beta large enough. Also |g|<=M_beta(h)=O_beta(1+T^(beta-1)). For beta=1 take g=log without truncation. On the actual smoothed range, its absolute value is <=M=O(log(2+Nk/h)). In this case the truncation debit is zero.

Round each row's left factor coordinates downward to a geometric grid with ratio 1+rho starting at xi, where rho=h/(10+10T) for beta>1, rho=h/10 for beta=1. In the symmetric case use the rounded H only for calculating this auxiliary derivative matrix on the left; this is not the physical output, so no asymmetric alteration of the feasible competitor occurs. Every rounded product tilde X satisfies X'/(1+rho)<=tilde X<=X' entrywise by nonnegativity. The derivative g has multiplicative Lipschitz constant T^(beta-1) for beta>1 (differentiate with respect to log x on the unclipped range, zero on the clipped range); log has constant 1. Consequently |g(tilde X)-g(X')|<=h per entry. The auxiliary matrix G=g(tilde X) has at most R distinct rows with

    R <= [ 2+ceil(log((c_beta N+2)/xi)/log(1+rho)) ]^k,

because its row is fully determined by the k rounded left coordinates. Thus rank G<=R and ||G||_F<=M sqrt(N), increasing M by one for the rounded lower endpoint. Combining the truncation, rounding and trace bound gives

    |<E,phi'(X')>|/N
       <= 2h + M sqrt(R) (q^(-1/2)+2/(sqrt(mn)L)).              (8)

Here |E|<=1 handles the two pointwise/total debits, and (2) handles the physical trace. For fixed k,beta and chosen h, M sqrt(R) is bounded by

    c_{k,beta} h^(-c_{k,beta})
          [1+log(2+mn q^4/h)]^(c_{k,beta}).

Taking q sufficiently large polynomial in mn,1/h (with exponent depending on fixed k,beta) makes the last term in (8) <=h. For an explicit deterministic choice, double q from 2 until the bound with fixed integer exponents and constant upper ceilings meets the inequality, replacing the natural logarithm by 2 times the binary length of its argument; polynomial termination follows from log^a(q)=o(q^1/4) for fixed a. This chooses a size, not a random bank or an optimizer. Exact transcendental evaluation is unnecessary for the construction of B.

Finally let A0=A tensor J_L. The mean quantization error in (2) is at most e=1/q+1/L. By the identity

    D(c,x)-D(a,x)=phi(c)-phi(a)-(c-a)phi'(x),

the sum difference at the smoothed X' is bounded, after division by N, by c_beta e for beta>1: phi is Lipschitz on [0,1], and (7) bounds the mean absolute phi'(X'). For beta=1 its bound is O(e[1+|log e|+log(2+Nk/h)]) because t log t has modulus at most e(1+|log e|) on [0,1], and the smoothed entry bounds control log X'. With the same polynomial-size q enlarged as necessary, this is <=h. The identical bound holds for smoothing and lifting near-optimal original factors (using N0=mn; enlarging the displayed constants covers it).

Now lower bound the physical infimum: take any near-minimizing physical competitor, smooth it to X' for at most hN increase, apply (6),(8) and the mean quantization debit, then apply scalar Jensen within each physical block of A0. The block mean Y of X' is a feasible original factorization by the literal averaging in Section 2. We obtain

    Dsum(B,X) >= V_phi + L² Opt(A) - 5hN.

For the upper bound take a near-minimizing original competitor, smooth it to positive factors (cost increase <=h mn), and lift it to the block-constant matrix. The discrepancy term vanishes exactly, and the same mean quantization bound costs at most hN. Taking the infimum gives the complementary upper error <=2hN. Choose h=delta/(10mn). Thus for every fixed k,beta,

    | (Opt(B)-V_phi)/L² - Opt(A) | < delta.                       (9)

The offset is computable to any required inverse-polynomial normalized accuracy in polynomial bit time for rational beta, via bounded integer-root or elementary logarithm approximations; only the squared-loss offset needs to be exact rational in the decision application below. This is an additive transfer of optimal objectives and actual feasible nonnegative rank-k factors, not a multiplicative relative-error guarantee after subtracting the offset. The construction is polynomial for fixed k,beta; for the squared case Section 2 gives the stronger uniform rank dependence.

## 4. Binary rank-two hardness and the simple-graph version

We spell out the independent primary gap needed, rather than relying merely on strict inequality in the older decision reduction. In Vandaele Proposition 1, for a clique instance G on s>=2 vertices and size threshold J, take d=20s³, alpha=(s+1)/s and X of dimension s+1 with leading block dI+A_G, last cross column/row d*1, and last entry alpha d². These are nonnegative integers of magnitude O(s^6). His C0=dI+A_G-alpha^-1 J_s, and threshold

    T=||C0||_F²-(d-1+J/(s+1))²

are rational polynomial-height. The yes-case has actual symmetric nonnegative two-column factors with loss exactly T (hence also ordinary two-term factors). The no-case for **every ordinary nonnegative two-term product** satisfies by his Lemma 4 / §2.4

    loss >= T + [ (d-1+J/(s+1))²
                 -(d-1+(J-1)/(s+1))² -20s² ].

The square bracket is strictly greater than 1: discarding (2J-1)/(s+1)² gives

    2(d-1)/(s+1)-20s²
      = [20s²(s-1)-2]/(s+1) > 1

for s>=2. Thus the same gap brackets both ordinary and symmetric NMF, with no assumption that the latter optimum equals the former. Normalize by M=max(1,max X_ij) and apply Section 2 to A=X/M, delta=1/(10M²), k=2, choosing the symmetric zero-diagonal compiler. The original scaled threshold is T/M². Form the explicit rational threshold

    T_bin=V+L²(T/M²+1/(2M²)).

For a yes-clique instance (5) gives a binary optimal value strictly below T_bin; for a no-clique instance it is strictly above. By the definition of infimum, the strict upper value admits literal feasible real factors below threshold; the strict lower excludes every such factor. All output dimensions, output entries and rational threshold magnitudes, numerators and denominators are bounded polynomially in s. The construction is deterministic polynomial time. This proves NP-hardness, indeed bounded numeric data and polynomial threshold encoding, for rank-two NMF and symmetric NMF with binary symmetric zero-diagonal input.

The binary input is not claimed PSD or completely positive (a symmetric binary PSD matrix with unit diagonal has very special structure). We answer the bounded alphabet question, and do not claim the separate open question of complexity when the unconstrained best rank-two approximation has exactly one negative entry.

## Reproduction

The exact fixtures verify literal finite-field blocks, all row/column and block means, physical centered operator bound through exact Gram PSD tests, diagonal deletion, arbitrary ordinary and symmetric product averaging, squared-loss transfer identity and explicit primal/dual norm inequalities, geometric-factor rounding and power-Bregman derivative identities for polynomial/rational cells, and the actual rational clique gap/threshold guards. The theorem and the polynomial-size guarantees use the proofs above, not a finite numerical grid. Independent hostile proof reviews and exact coefficient replay passed (51,120 exact controls, byte-identical). Run `bash replay.sh` with a Python environment containing SymPy.
