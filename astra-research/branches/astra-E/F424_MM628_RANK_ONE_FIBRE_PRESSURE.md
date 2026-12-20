# Beyond minimal growth: large projective fibres force smaller impossible matrix multiplications

Characteristic zero. Scope: excludes certain l≥6 charts in hypothetical 6×2×8 rank≤71; not a new unconditional lower. Definitions as in F421. Write p=dim P=8+l, and s=l−5 so p=13+s.

## Uniform version of F421

The proof of F421 works whenever n,m≥3 and a generic first-column chart for an exact (n,2,m) decomposition has dim(DJ)=n+m−1. It yields the conditional lower R≥2nm−6. In detail the rank-one coordinate rays correspond bijectively on each side because annihilation on either hyperplane has codimension at most one. If g≤n+m there is at most one relation on the pure directions, and hence at most one generic residue output direction, carried by a polynomial residue of degree≤2. Project-and-restore costs at most six terms (F350), giving R≥2nm−6. If g≥n+m+1, the rank-(m−1) Steiner bundle for the full μ on P^{m−1} has at least (m−1)+n+2=n+m+1 unstable hyperplanes; [Vallès](https://jvalles.perso.univ-pau.fr/mathzeit.pdf), Thm 3.1, gives joint evaluation in the binary multiplication Sym^{n−1}×Sym^{m−1}→Sym^{n+m−2}. The full support argument bounds dim WT kerW ≤R−nm−(n+m−2), whereas the independent two-column shifts give at least (n−1)(m−1). Hence R≥2nm−1 in the convolution branch.

## Fixed physical-direction criterion for any s

At a generic t, for a fixed projective right ray [β], let f_R(β) denote the dimension of the subspace μ*(P*)∩(D*⊗β), not a count of physical terms. If f_R(β)≥s+1, then restriction to U'=ker β has

  dim(D·U') = dim P−f_R(β) ≤ 12.

The nonsingular bilinear dimension bound forces equality, since D has dimension6 and U' dimension7. If β is a **constant physical direction as t varies**, the same ambient restriction U' can be applied to both contracted right rows for every t. Restricting the full exact scheme, and projecting its output back to the retained right columns, then gives exact (6,2,7) with generic minimal growth. Importantly, removing terms with zero restricted factors or projecting outputs can only further decrease the restricted pointwise-product span; exactness and strong normalization force the lower 12 after these removals. The uniform F421 bound is at least 2·6·7−6=78, so a candidate with R≤71 is impossible.

By restricting both left physical columns to the annihilator of a fixed left ray [λ] whose fibre dimension f_L(λ) is at least s+1, the same count gives generic dim(D'J)=12 for (5,2,8), hence at least 2·5·8−6=74 terms. Thus in particular an l=6 candidate with R≤71 **must have fibre dimension exactly one over each coordinate ray of a rank-one physical pencil** on either side. A fixed projected ray is equivalent to a rank-one physical pencil, after excluding zero terms. A two-dimensional fibre over a moving physical pencil is not forbidden by this argument.

## Moving-direction criterion at a single chart for s=1

Let p=14, and let a projective right ray at one strongly normalized chart have fibre dimension2, so the exact restriction U'=ker β gives minimal product dimension12. Take the support S of the restricted bottom input forms; S may omit some coordinates, independently of whether t is generic for unrestricted terms. The 42 independent originally retained output vectors from *the second contracted column* are supported inside S, as is the 12-dimensional cross product kernel. Thus |S|≥54. If the restricted pointwise product chart has ≥14 distinct pure evaluation directions on S, Vallès applies (rank6 over P^6, k=6). Binary convolution on S yields 30 independent two-column shift discrepancies before output quotient. Let O be the span of output columns outside S, dim O≤R−|S|, and use Wbar: k^S→W/O. This is onto, and dim ker Wbar≤R−48. Since its kernel contains the 12-dimensional product span, and T enlarges that span by at most one, dim Wbar T kerWbar ≤R−59. The shift discrepancies still have span at least 30−dim O. Therefore R−59≥30−(R−54), and R≥72 by integrality. This rules out a moving doubled right fibre whenever ≥14 pure evaluation directions survive restriction.

Likewise for a doubled left fibre restrict the five retained physical rows (on both contracted columns), and take S where the first-column evaluation restricted to these rows is nonzero. The *first contracted column* witnesses all 40 retained outputs inside S, so |S|≥52. Vallès now has rank7 over P^7 and k=5, again ≥14 surviving evaluation directions. The 28 two-column shifts and upper R−59 give R−59≥28−(R−52), hence R≥70. So at hypothetical R=68/69 a moving doubled left fibre must also have at most 13 pure directions after restriction.

These inequalities do not require fibre rays to be coordinate rays if the same support argument applies. The open cases include no doubled fibres and restricted direction counts 12/13; they are not excluded by Vallès.
