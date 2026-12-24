# Sharp degree–dimension–rarity interpolation

A complete strengthening of the all-degree theorem in ARRAY.md. Same shared W law and exact secondary rare dyadic rounding, hence still exact ALL analytic means, but when the requested covariance guarantee is only for output functions of known total degree <=d in a given block, the optimal main-real guard improves. No hardware extrapolation, no full convex order for the shared law.

For d>=2, let K=floor(d/2), ell=ceil(log2(1/eta)), k=min(K,ell). Then the exact optimal default normalized grid radius r (up to universal constants, ordinary grid step within a constant of r times t) is

    r² = Theta( eta * min(1, sqrt(k eta^(-1/k)/m)) ).                   (7)

Equivalently the guard is

    .5 log2(1/eta) + .25 log2^+( m eta^(1/k) / k ) + O(1).             (8)

For d=2 or3 and m eta >>1, the guard is only .25 log2(m/eta)+O(1). When d is large enough (K>=ell), eta^(-1/k) is between 1 and 2, which recovers the all-degree frontier. For d=1 alone, ordinary independent Cartesian adjacent SR already integrates the whole degree-one family and is covariance dominated by the independent circular law, with no rare correction needed. The construction for d>=2 remains universally analytically unbiased even outside its covariance degree scope. Lower bound is only for ordinary real adjacent default on midpoint input and the stated degree-limited comparator; the rare branch itself is unrestricted except unit support and required unbiasedness.

## A. Upper construction

Use exactly README §§1–2. Select a smaller absolute constant a=1/32. Instead of (4), choose power-of-two r maximal satisfying

    s=2Rr <= a,       (m s^4)^k eta <= (a^4 k)^k .                    (9)

Thus r is within factor 2 of the real continuous threshold, R is as before, and (7)'s upper construction follows. All actual dyadic storage, default/rare probabilities, relative variants and scalar secondary law remain the same. The only new analysis is weighted H² restricted to polynomials of total degree<=d.

Let B=m s^4. The default's m r^4=B/(2R)^4 <= a^4 k eta^(2-1/k)/16 <= a^4 k eta/16 <= a^4/16 (since eta<=1/2, k<=ell, eta ell<=1). Also r²<=a² eta/4. The unchanged ungraded H² bound (5) makes the default contribution <=2(a²/2+9 a^4/16).

If K>=ell, then eta^(-1/k)<=2, B<=2a^4 ell, so the unchanged bound gives the rare coefficient <=eta exp(10 a^4 ell)(2a²+18a^4 ell) <=4a²+144a^4; this plus default is <1. Thus the original ALL-degree comparator holds in this case.

If K<ell, set t>=1 by t²=max(1,B/(a² k)); here k=K. For any fixed W in the rare law, use independent centered variables Y_i bounded by s as in §3, but scale the a-th Hardy column (scalar monomial exponent denoted b here) by t^{-floor(b/2)}. The new scalar Gram Γ_i' for columns Y_i^b/t^{floor(b/2)} has constant diagonal 1. Its constant coupling a_i' satisfies

    ||a_i'||² <= sum_(b>=2) s^{2b}/t^{2floor(b/2)}
               = (s^4/t²)(1+s²)/(1-s^4/t²) <= 4s^4/t²,

because first moment vanishes. The nonconstant block B_i' has norm<=trace<=s²+(s^4/t²)(1+s²)/(1-s^4/t²)<=2s². The same Schur complement and top eigenvector overlap as §3 give lambda<=1+5s^4/t², second<=2s², nonconstant top squared projection<=9s^4/t². Product compression onto nonconstant coefficient space therefore bounds the transformed tensor map by squared norm

    exp(5B/t²)(2s²+9B/t²).

For a polynomial F centered at zero with total degree<=d, restore its coefficients by multiplication t^{sum_i floor(alpha_i/2)}. This costs squared norm factor at most t^{2K}=t^{2k}; crucially degree-one columns do not pay this factor, so odd and even d are handled sharply. Consequently the weighted rare contribution to squared-loss coefficient is at most

    eta t^{2k} exp(5B/t²)(2s²+9B/t²).                                 (10)

If t>1, B/t²=a²k and eta t^{2k} <= a^{2k} by (9). Thus (10) <=(a² exp(5a²))^k a²(2+9k) <= 11a², since a² exp(5a²)<=1/4 and k>=1. If t=1, B<=a²k<=a²ell; use eta exp(5a²ell)<=2 eta^(3/4), eta^(3/4)ell<=4 as before, making (10)<=76a². For literal a=1/32, either rare bound plus the default bound <1. This proves covariance domination for every centered scalar polynomial of degree<=d. The actual law and grid values are unchanged apart from scale. No infinite coefficient series issue for degree-limited F; full Gram bounds are over complete ℓ² spaces, with that finite polynomial restriction at the last step.

Composition: a polynomial DAG may have different block-degree budgets d_i for its final formal error polynomial (one degree per block, other variables treated as constants). Choose the corresponding r_i using (9) for each block. Reverse conditional replacement by independent ideal phases works because fixing other variables cannot increase the given block degree, and candidate distribution always has exact analytic means. If a block dependence is arbitrary holomorphic or unbounded degree, revert to README all-degree scale. No need to bound the global total degree if individual block budgets known. All-real ordinary path probability and actual rare grid storage follow unchanged.

## B. Lower construction matching every degree and rarity

Use the same real midpoint defaults as README §4. Write X=Re S(E), S(z)=sum_i z_i². Exact degree-two unbiasedness gives E X=0, X=m r² on default, hence E[X|rare]=-(1-eta)m r²/eta. The one-coordinate bound r²<=eta/(1-eta) follows exactly as before from analytic second moment zero and unit error support.

For any integer j in [1,K], apply the covariance comparator to F(z)=S(z)^j (degree 2j, centered at 0). With independent ideal circle phases,

    E |S(Z)|^{2j} = sum_{alpha in N^m, |alpha|=j} (j!/alpha!)²
                  <= j! * sum_{|alpha|=j} j!/alpha! = j! m^j.

Orthogonality of distinct monomials of Z_i² gives equality; inequality uses alpha!>=1. On rare branch Jensen for |X|^{2j}, and |S|>=|Re S|, imply

    eta * ((1-eta)m r²/eta)^{2j} <= E |S(E)|^{2j} <= j! m^j.

Thus

    m r^4 <= (j!)^{1/j} eta^{2-1/j}/(1-eta)^2 <= j eta^{2-1/j}/(1-eta)^2.

Minimizing over j gives the lower threshold up to constants. Indeed for g(x)=x exp(log(1/eta)/x) on positive x, g decreases until log(1/eta) and increases thereafter. Let L=log(1/eta)>=log 2. If K<=L the best integer is K and k=K; otherwise k=min(K,ell) lies between L and 3L, and g(k)<=3 e L while the unrestricted real minimum is e L. Hence k eta^(-1/k) approximates the optimal integer value within factor 3 for all K, eta. Combining with one-coordinate bound matches (9) exactly in order, giving (7) and (8). This proof needs no exponential moment bound for finite degree. For unrestricted degree it agrees in order with the sharper direct exponential lower in README.

## C. Scope and prior

Same prior-art gate as README; finite-degree exact real unbiasedness for nonlinear reuse is not the standard stochastic-rounding analysis. The earlier finite-degree holomorphic complex law uses always-complex grids and degree-dependent guard; neither the ordinary real default probability nor this sharp joint degree–dimension–rarity tradeoff is covered. No claim independent proof of known Hardy or multinomial identities. Exact reproducibility checker adds the rational guard optimization, graded-tensor bounds ledger for very large degrees and rarity, and actual finite mixed-moment fixtures. All executable changes are checked; original package preserved unchanged. Full independent hostile review required.
