# Exact real rank and local rational rank obstruction for the unweighted crown

Let T_l=Σ_{i≠j}Π(a_i+b_j), the isolated crossing moment tensor on three independent copies of its coordinate space. Its concise space has dimension 2l−1. These statements do not refer to an entire matrix-multiplication tensor.

## Real and complex exact rank for l=5,6,7,8

Choose L=l−1, t0=1−l/3, u=−t0, h=u−l+1, k=u+Lu²/(l−4), and s3=−u²/(l−4). The slope cubic P(t)=t³−ht²+kt−s3 has one rational root t0; the quadratic discriminant of the other two is

    D_l = l(l²+2l−27)/(9(l−4)) > 0  (l≥5).

The quotient polynomial at t0 gives t0(2−1/(l−4)), so the three roots are distinct. For each root t put n(t)=−1+h−t+L(k−ht+t²), w=n(t)/P'(t), and a=1+l/n(t). The rational anchor has n(t0)=−(2l−9)/(l−4); the resultant of n and the cleared other-root quadratic is −81 l²(l−4)^4(2l−9). Thus every weight and mean shift is defined.

Use w·Π(u_i+t v_i+a(x+y)) for each of the three slopes and each name. The required centered moments are L,−1,−1,L, mixed one-mean moments L,−1,L, while the chosen relation on h,k gives Σ w a³=L. The two-mean one-centered terms cancel because Σ_i u_i=Σ_i v_i=0 for identical palettes. The moment identities are Lagrange remainders: Σ_roots f(t)/P'(t) is the degree-two remainder coefficient. Exact witnesses over Q(√D) for l=5…10 verify every (2l)³ entry; see construct_crown_unweighted_real_rank.py and B-E35-CROWN-UNWEIGHTED-REAL-EXACT.json.

The previously verified exterior flattening gives rank ≥3l also for border rank in characteristic zero at l=5,6,7,8. Therefore both real and complex rank and border rank are exactly **15,18,21,24** respectively. This does not close rational rank at l5. For l9+ this upper applies, but the tested lower methods no longer always match.

## The equality component is smooth and one-dimensional after term scaling

Vary K in the conic parametrization r=2l(l−(l−4)K)/((l−4)K²+3l), t0=r−(l−1), Y=l+Kr, and u=t0(t0−1+Y)/(2((l−1)t0+1)/(l−4)). The same slope relation holds; at K=0, u=−t0 and dt0/dK=−2(l−4)/3≠0. Thus the family moves a genuine projective centered slope, beyond the 2(3l) independent term-rescaling tangents.

At the exact samples l=5…8, evaluate the full unsymmetric Brent Jacobian over two split primes in Q(√D). Its ranks 374,557,776,1031 give the characteristic-zero lower bounds; combined with the exact curve and term gauges, they are exact. The modulo-gauge tangent dimension is one, with a matching integral real curve, hence the indicated local component is smooth. The symmetric tangent ranks 134,197,272,359 give the same conclusion for Waring decompositions. See audit_crown_unweighted_real_tangent.py and B-E35-CROWN-REAL-TANGENT-MODULAR.json.

Fix labels and the orbit permutation of the 3l rank-one tensors on this branch. Their S_l-equivariance equations are closed polynomial equalities of rank-one products (not selection of individual factor scales). They hold on the entire irreducible component containing this smooth point, since the one-parameter family with scales fills the local component. For l=5 the earlier arithmetic orbit obstruction excludes any rational minimal decomposition on this component. Other irreducible components are not excluded. A minimal decomposition of a concise tensor may be studied on the concise subspace: pair vectors are independent in all legs, otherwise one summand can be removed, and thus each factor is in the image of the associated tensor flattening.

## More than a full-equivariance restriction: common-name 3-per-name locality

Suppose a rational rank-3l decomposition has each summand localized in the *same* label i in all three legs, with arbitrary mean plus its two centered label directions. There is no assumption of S_l orbit invariance. The fully centered coefficient assigned to each name is uniquely determined: test one label by choosing supporting pairs (i,j) and (i,k) in two of the legs, and a supporting pair meeting i in the third. The same test distinguishes each one-mean mixed matrix (two centered legs). Since the fully centered binary local tensor has rational rank three, every label takes exactly three terms. The two centered slices and one mixed slice together span all symmetric 2×2 pair matrices (their differences isolate both diagonal directions). The three available pair dyads are independent and individually symmetric. Doing this in all three phases forces the same three projective slopes across phases, and uniquely determined mean shifts in every leg. In particular there is one common shift a_t(x+y) within each term, as in the formulas above.

A different palette for each label must also match both *two-mean* moments q0=Σ w a², q1=Σ w t a²; otherwise the weighted centered linear form does not vanish. This invalidates an attractive but incorrect mean-only cancellation scout. For three finite slopes, write h,k for their first two elementary sums, Δ=(l−2)h+k+l²−4l+3. Exact reduction modulo P gives

    q0 = (l−1)(1+l/Δ)
    q1 = ((l²−2l+2)h−k+l³−4l²+6l−3)/Δ.

There is no denominator zero in the nonzero-weight distinct-slope chart. Thus matching q0 fixes Δ; matching q1 then fixes h (coefficient l(l−1)), hence also k and the same slope set. If one slope is infinite, the two finite slopes r,s satisfy r+s+Lrs=1. Then q0=L, disjoint from the finite case; q1=(l²−2l+2−r−s)/(l−2+r+s) fixes their sum. Its denominator cannot vanish rationally: a vanishing denominator forces rs=1 and discriminant l(l−4), a nonsquare for l≥5. Thus the local but non-equivariant same-label chart in fact forces a common palette. At l5 it cannot reach 15 rational products. Formulas reproduced by audit_crown_unweighted_moment_compatibility.py.

## Two-block attempt (2+3 at l5), including nonlocal group mean shifts

Partition names into a size-two group and a size-(l−2) group. Allow the larger group a full common centered three-slope palette with arbitrary shifts in the **three independent group means**; allow the smaller group at most three rank-one contributions after contraction to means (covers three transposition pairs). This is a distinct, less rigid scope than the preceding individual-label locality.

Fix the larger group's palette. Extend the *same* palette to all names as a reference using the global means. Its pure error is lδ·ξ³, where ξ is the global combined mean. Its mixed labels already force the larger-group internal shifts uniquely. The necessary group-two pure mean residue is therefore three independent cubes from the reference small group minus lδ·ξ³. Write x=x_1+y_1,y=x_2+y_2,z=x_1+y_2. The small-group internal mixed moments are A=x+(l−2)z, M=−x, B=x+(l−2)(x+y−z). If f_t=w_t m_t are the three independent reference small-group shifted mean forms, then their moments are A,M,B and

    l ξ = A+B+(l−2)M = Σ_t f_t · [1+(l−2)t+t²].

Every coefficient is nonzero for rational slopes: discriminant l(l−4) is nonsquare, and the infinite slope uses leading coefficient 1. In the independent mean coordinates, residual is aX³+bY³+cZ³+d(X+Y+Z)³ with a,b,c≠0, d≠0 iff δ≠0. The polynomial adjugate commutation necessary for rank≤3 (on three slices) has skew entry −abcd; hence δ must vanish. At l5 this forces the already excluded exact rational 3-orbit palette. The independent direct symbolic l5 commutator calculation gives the identical factor 4h²+33h−k+68 after stripping denominator factors, B-E35-CROWN5-TWO-GROUP-LOCAL-ANALYSIS.json.

None of these local/component results proves global rational rank >15; completely nonlocal components are still open.
