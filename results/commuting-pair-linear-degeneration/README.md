# Optimal linear degeneration order for split commuting pairs over infinite fields, near-linear over finite fields

28 December 2026. **Theorem.** Let F be any original field and T=(I,A,B) three n-by-n slices. Split n-term polynomial degeneration over F holds exactly when A,B commute and both characteristic polynomials split over F. For all such pairs the degeneration order is at most 24n over infinite F, and at most (24+7 ceil(log_Q n))n over F=F_Q. The normalized polynomial strict error degree is at most twice the order. The worst-case optimal order has scale Theta(n) over every infinite original field (including C and R with split spectra), by the nilpotent Jordan example; for every finite original field the upper is within one logarithm of this lower. The result changes the cubic general commuting-pair bound of Ganesh–Koiran–Oliveira by a polynomial factor, with no regularity assumption on either slice. No field extension, analytic branch assumptions, four-or-more-slice generalization, or ordinary MM exponent claim.

## 0. Prior and scope

Ganesh–Koiran–Oliveira, [arXiv:2608.10179v1, Theorem 4.5](https://arxiv.org/html/2608.10179v1), prove over C an explicit general commuting-pair order bound 2(n−1)^3+3(n−1)^2+3(n−1) and cubic error degree. The Motzkin–Taussky commuting-pair theorem, Guralnick's irreducibility proof and Weyr/centralizer basis machinery are classical; see [Guralnick 1992](https://doi.org/10.1080/03081089208818123), and the accounts in GKO §1.1. Our preceding [all-field cubic split theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/b46675e4) pins the original-field criterion, but has cubic order. The public [conductor/finite-field exact order theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/fe50d313) gives the exact Jordan and monomial-algebra lower frontiers. We replace the cubic construction entirely: lift simultaneous module homomorphisms through nested split polynomials, then use depth-dependent valuations and diagonal weighting to solve the remaining same-eigenvalue blocks over F[[t]]. Hensel contraction and Lagrange interpolation are elementary classical tools; the new part is the commuting lift and coordinated pole accounting, yielding linear worst-case order over infinite F. Direct current arXiv/GitHub/2025–26 searches for improved commuting-pair polynomial degeneration order found the cubic GKO theorem and the classical qualitative results, not an equal-scope improved general bound. Bounded prior assessment only.

## 1. Necessity and split chain coordinates

For necessity, any literal n-term polynomial degeneration gives regular normalized matrices after dividing by t^q and right-normalizing the first slice by its regular inverse. Over F(t) the normalized pair is simultaneously diagonalizable, because the first slice is full-rank and both factor banks and first-slice weights are invertible. Every rational eigenvalue is regular (root of monic characteristic polynomial), and the characteristic polynomials of the limits split over F by reduction. Commutativity is preserved by specialization. Flattening rank n is a lower bound.

For sufficiency, decompose A by its split primary eigenvalues, preserved by B, and work in one primary component with A=alpha I+N where N nilpotent. Order the Jordan chains by increasing length l_i, i=1,...,b; put S=max l_i and b_j=#{i:l_i>=j} for 1<=j<=S, b_0=b_1=b. Then sum_j b_j=n0, the dimension of this component. Use the monomial module basis 1,x,...,x^(l_i−1) of F[x]/x^l_i, with N multiplication by x.

Every block of B from source length l to target length L is a module homomorphism, hence a polynomial multiplier on the source generator, divisible by x^max(0,L−l) in the target quotient. Its coefficients are in F. The constant parts of the maps among chains of equal length form a square matrix for each length. These matrices have split characteristic polynomials, since in the ordering by decreasing nilpotent level followed by increasing length they appear as repeated diagonal blocks of the block-upper-triangular B (positive multiplier exponents move to earlier level, and constant maps can land only in length <= source length). Change generators by a fixed invertible matrix within each equal-length group to triangularize that constant matrix over F, with zero lower constant entries. These changes preserve all Jordan chains. This is the classical Weyr-type basis already used in GKO/the previous cubic theorem.

For labels use the balanced initial polynomial sequence lambda_i(t) from the conductor theorem: i=0,...,r−1 distinct as rational functions, vanishing at zero; distinct multiples of t over an infinite field, and t times base-Q digit polynomials over F_Q. For any list of r initial labels, sum of valuations against a fixed other label is <=W_F(r−1)<=2(r−1), where W_F(d)=d for infinite F and sum_(a>=0) floor(d/Q^a) for F_Q. Each difference valuation is <=1+ceil(log_Q r) over a finite field, and equals one over an infinite field. The prefix counting proof is that at depth a, any index shares its initial base-Q digits with at most floor((r−1)/Q^a) other initial-list indices. Distinct indices in the affine t-polynomial parameter field, not evaluations at the small base field, are used throughout.

## 2. Nested split module deformation, preserving every physical commuting block

Take h=3 for infinite F and h=3+ceil(log_Q n0) for finite F_Q. The diagonal B shift labels eta_i(t)=lambda_(i−1)(t), one per physical chain. With L_j=3h b_(j−1) define shared A-depth nodes

    xi_j(t) = t^L_j ( t + t lambda_(j−1)(t) ),       j=1,...,S.

Each has valuation L_j+1. The L_j are nonincreasing with depth. Nodes with unequal L are distinct by valuation; those with equal L are distinct by their second labels. All are in tF[t]. For all i!=j,

    min(L_i,L_j)+1 <= v(xi_i−xi_j) <= L_j+1+v(lambda_(i−1)−lambda_(j−1)).           (1)

When L differ the first term gives equality v=min(L_i,L_j)+1; when equal the valuation is L_i+1+v(lambda diff). In particular all nodes are distinct and for each i the sum of valuations with any other nodes is <=sum_j L_j +3S, since the prefix bound counts all r=S labels.

Replace the i-th chain with the free R-module R[x]/p_(l_i)(x), where

    p_l(x)=prod_(1<=j<=l)(x−xi_j(t)).

Use its same monomial coefficient basis; the deformed A(t) acts by alpha plus multiplication by x. It has polynomial t entries and original constant part A. Nesting p_l | p_L for l<=L is the key. For each original block from length l to L expressed by multiplier g(x) x^max(0,L−l), lift it to the multiplier

    g(x) p_L(x)/p_l(x) if L>=l, and g(x) if L<l.

These maps are well-defined module homomorphisms: in the first case multiplication by p_l annihilates the image modulo p_L, and in the second p_L divides p_l. Division between monic nested polynomials is exact, with coefficients in F[t]; reduction in the target monomial bank uses the monic p_L and is polynomial. The special fiber is exactly the original B block. Add eta_i(t) times the identity on the i-th chain; this is also a module homomorphism tending to zero. Call the resulting matrix B(t). By construction A(t),B(t) commute exactly over F[t] and converge to A,B in the coefficient sense.

Pass to values at the split A nodes on each chain. This is the ordinary Vandermonde change of coefficient coordinates E=directsum E_i with E_i row j=(1,xi_j,...,xi_j^(l_i−1)). Its entries are regular. By the Lagrange inverse formula and (1), every entry of its inverse is regular after multiplication by t^q_A, where

    q_A <= sum_j L_j +3S <= 6h n0 +3 n0.                                      (2)

Indeed sum_j b_(j−1) <= b+n0<=2n0. In evaluation coordinates, A(t) is exactly diagonal, scalar alpha+xi_j on the shared depth-j block, and B(t) is block diagonal over these distinct labels. For a fixed j, the block B_j has one coordinate for every chain of length at least j, a suffix in the chain ordering. Its matrix entries are the lifted multiplier polynomials evaluated at xi_j. If a target chain has node xi_j but the source lacks it, then the nested multiplier p_L/p_l vanishes at that node, so no additional off-depth coupling occurs. This proves the literal block decomposition, not an approximation to eigenvectors.

## 3. Weighted diagonal conjugation at each shared A node

In each depth-j block, order chains by the original increasing lengths and within-group triangular order. Its diagonal entries beta_i(t) equal the original triangular B constant diagonal b_i plus eta_i(t) plus a polynomial of xi_j with zero constant term. Thus original unequal b_i remain separated at valuation zero, and original equal b_i acquire distinct eta_i differences, unaffected by higher-order xi_j corrections. For every distinct active pair,

    v(beta_i−beta_k) <= h−2.                                                  (3)

This includes all finite fields: eta indices are distinct balanced labels with maximum difference valuation <=1+ceil(log_Q n0), and xi_j has valuation L_j+1>=3h+1. All entries of B_j are regular.

Conjugate B_j by the diagonal matrix D_j whose entry on physical chain i is t^(h i). Use D_j^(-1) B_j D_j. Every upper off-diagonal entry then has valuation >=h, since the column index exceeds the row index. For a lower off-diagonal from source index k (length l) to target i>k (length L), there are two cases.

* L=l: the original lower constant entry of the equal-length polynomial multiplier is zero by §1, so its value is divisible by xi_j. This has valuation L_j+1>=3h b_j+1. Conjugation loses h(i−k)<=h(b_j−1). The result has valuation >=h.
* L>l: the original lift contains the factor p_L/p_l, whose value at xi_j (j<=l) includes xi_j−xi_(l+1). Its valuation is >=L_(l+1)+1=3h b_l+1 by (1). Conjugation loses h(i−k)<=h(b_l−1), since every chain in that index interval has length at least l. Again the result has valuation >=h.

This proves that the weighted physical block is diag(beta_i)+E_j with zero-diagonal E_j, all off-diagonal entries of valuation >=h. It is not necessary to multiply a general inverse Krylov determinant by the perturbation size, and in particular there is no product of n such valuations. The depth-dependent schedule in (2) ensures the total penalty remains linear in n0 times h, even when one chain is very long and many chains are short.

## 4. Explicit split formal diagonalization and pole bound

Work in the complete Laurent-series field F((t)) with valuation ring F[[t]]. For an active depth block diag(beta)+E as above, if its size is one it is already diagonal. Otherwise for each target i seek eigenvector v=e_i+w with w_i=0 and eigenvalue mu_i=beta_i+delta, where

    delta=(E(e_i+w))_i,
    w_k = [delta w_k − (E(e_i+w))_k]/(beta_k−beta_i)   (k!=i).                 (4)

For any w with all other coordinates in tF[[t]], delta has valuation >=h, and the right side has valuation >=h−(h−2)>=2 by (3). Moreover for two such w,w', the valuation of their difference increases by at least two under this map: delta−delta' is a linear form in w−w' with coefficients of valuation >=h; the difference of the numerators has valuation >=h+min_k v(w_k−w'_k), and each prescribed division loses at most h−2. Starting at zero, iteration converges coefficient-wise in the complete ring to a unique solution. It constructs every desired finite precision by finitely many exact formal coefficient operations, even in characteristic two. Equations (4) are exactly the eigen-equations. The resulting eigenvalue correction has valuation >=h, so all mu_i differences retain their beta_i difference valuations: the eigenvalues are pairwise distinct and regular. The matrix S_j of these vectors reduces to I and has regular inverse. This is a direct t-adic fixed-point proof; no field extension or algebraic-root oracle.

Undo D_j. The rank-one joint projectors within this A-depth block are

    P_(j,i) = D_j S_j E_ii S_j^(-1) D_j^(-1),

and their entries have valuation >=−h(b_j−1), since conjugating a regular matrix only shifts each entry by h(i−k). Restore the full physical coefficient basis by E^(-1) (and E on the right); (2) gives a common joint projector pole budget

    q <= q_A+h(b−1) <= (7h+3)n0.                                             (5)

The projectors have ordinary rank one over F((t)), sum to I, and give the exact weights (1,alpha+xi_j,mu_i) in the three physical slices A(t),B(t). These weights are regular. Multiplying each projector by t^q makes it regular. A regular rank-one formal matrix factors into two regular vectors: take a primitive vector in its first line and use a unit coordinate to recover the row coefficients. Thus t^q(I,A(t),B(t)) is a literal n0-term sum of regular F[[t]] vectors with third coordinates (1,alpha+xi_j,mu_i). Truncate each of these three vectors per term through degree q; their sum agrees through degree q, and is t^q(I,A,B) plus higher powers. Its normalized polynomial strict error degree is at most 2q, and all rank bounds are valid at every nonzero parameter over any extension because the resulting terms are literal polynomial products. Coefficients were generated over F throughout; the introduction of formal series is only a way to calculate finitely many coefficients, not a change of field or a Puiseux ramification. Direct-sum the primary components, pad their orders to their maximum, and undo the constant basis transformations.

For infinite F, h=3 yields q<=24n. For F_Q, h<=3+ceil(log_Q n), yielding q<=(24+7 ceil(log_Q n))n as claimed. Restriction through any fixed rectangular embedding of this normalized triple preserves the polynomial order. No assertion about nonsplit characteristic spectra is added to the earlier exact criterion.

## 5. Sharp worst-case scale over infinite F

Take (I,J_N,0) with one nilpotent Jordan block J_N. In any literal optimal n-term split polynomial degeneration of order q, normalize its first slice on the right by its regular inverse, obtaining J(t) with J(0)=J_N. The normalized actual first-slice rank-one summands give t^q P_i regular, and the eigenvalues beta_i(t) reduce to zero by the monic characteristic polynomial test. Therefore if q<N−1,
    J(t)^(N−1)=sum_i beta_i(t)^(N−1) P_i(t)
would reduce to zero, contradicting J_N^(N−1)!=0. The conductor theorem gives the stronger finite-field example W_F(N−1), but no logarithmic lower bound is claimed. This proves the matched linear worst-case scale over every infinite field and near-linear finite-field upper.

## Reproduction

The exact fixture exercises actual nested finite-field module homomorphism lifting, physical evaluation changes, full depth-block diagonal weighting and valuations, exact finite t-adic contraction and literal leading tensor coefficients, including multiple unequal chain lengths and equal-length blocks in the triangularized basis. Independent exact replay reproduced all 6,734 controls byte-for-byte, and independent hostile proof review passed. Finite controls are not substitutes for the symbolic proof over all original fields.
