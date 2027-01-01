# Odd matching: canonical link and homogeneous product-bank reduction

**Analytic local argument, 1 January 2027.** The proof below pertains to the hypothetical extension-maximal exact length-21 tape with the prescribed odd matching graph (6,6,6), exact six old axes, and no old-empty labels in the indicated directed links. It is not a standalone theorem without the earlier native support and literal rank premises. The active-axis support-four theorem and the old-axis plane guards are separately kernel checked; the complete link and matched/unmatched dispatch is still being formalized.

For one directed link, let Γ be the dimension-three physical Gamma evaluation code on the nine unknown literal labels. Let b0,b1 be the old beta words; no coordinate is simultaneously zero. Choose c nonzero so u=b0+c b1 is nowhere zero, set t=b1/u, S=uΓ, and P=S+tS. The native old-product code has dimension four, with linear synthesis f given by the literal unknown U factors. Its relation kernel K has dimension two. The two original endpoint product images f((1-ct)S) and f(tS) are distinct independent one-dimensional C-solo lines. Each known pure-axis class has at most four labels from the opposite old word support >=5; a nonzero killed normalized eigenword requires at least five labels. The full ratio class has size at most six, by the fullpoint-six capacity. These are native physical premises, not assumptions on an arbitrary code.

## 1. Canonical two-word kernel

If K were contained in S, for w in K the two quantities f((1-ct)w) and f(tw) lie in independent endpoint lines, and their sum with coefficients 1,c is zero. Both are zero, hence tK is contained in K. The diagonal map with entries t has exact eigenspace projectors, including repeated ratios. Each nonzero invariant fibre of K requires a killed eigenword with support at least five. Two fibres cannot fit in nine literal labels. A single supported class has at most six labels, leaving at least three coordinate coloops, contrary to the coloop bound two. Therefore K is not contained in S.

It follows that S intersect K is one-dimensional. Take a nonzero word h on that line. Again independence of the two endpoint images implies th belongs to K. If th is proportional to h, its support is a single killed ratio fibre, excluded by the generic-fibre terminal and the pure-axis sizes. Hence h,k=th form a basis of K. In particular h_i=0 exactly at the coloops. Endpoint physical Gamma rows must be independent: if both were in one fixed rowline, its two-dimensional physical annihilator would inject into S intersect K as two independent killed words.

Using the reciprocal opposite endpoint in the mirror link, the independent solo pairs and the physical singleton-profile/plane8 guards exclude two coloops. Thus at most one coordinate is a coloop. The two links share the same literal relation kernel after the exact orientation identification. Their bases are related by a fixed invertible 2-by-2 change of basis. On noncoloops their projective ratios are therefore related by one projective transformation.

## 2. Basis adapted to original-axis images

Choose v0,v1 in S with nonzero respective endpoint images. The opposite endpoint multipliers send them into K. Write

    t v0 = A0 h + B0 k,
    (1-ct)v1 = C h + B1 k.

Subtract B0 h from v0 and a suitable multiple of h from v1, obtaining x0,x1 with

    t x0 = A0 h,   (1-ct)x1 = A1 h.

The three words h,x0,x1 form a basis of S by the independent endpoint images. Lift through the physical code isomorphism: for fixed physical rows r0,r1,r2,

    u_i Γ_i = h_i r0 + x0_i r1 + x1_i r2.

An axis is called active if its corresponding A_j is zero. The nonzero x_j then lives entirely on its pure-axis class; the exact physical support theorem makes that class size four. If A_j is nonzero, its axis cannot meet a noncoloop (the displayed multiplier equation with h_i nonzero forbids it).

## 3. Uniform outer-bank bound in the unmatched case

At noncoloops, abbreviate the projective coordinates as (h_i,k_i). The canonical equations are

    k_i x0_i=A0 h_i^2,
    (h_i-ck_i)x1_i=A1 h_i^2.

Clear only denominators corresponding to nonactive axes. These are nonzero at every noncoloop. With r active axes the resulting physical row is, up to scalar, a fixed homogeneous vector polynomial of degree 2-r in (h_i,k_i), plus one fixed-axis contribution on each active class. Explicitly put D0=k, D1=h-ck. Multiply by the product of nonactive D's; the polynomial has r0 times that product and, for each nonactive j, A_j h r_{j+1} times the product of the other denominators. Every term has the same degree. No division at an active-axis root is needed.

For the mirror link write s for its number of active axes. Both homogeneous vector polynomials use the same projective coordinates after the invertible kernel basis change. If active classes in the two links meet on a noncoloop, the projectivity makes their entire noncoloop fibres coincide. Full size four and at most one common coloop make their full classes coincide as well. If no such matched class exists, active classes across links are disjoint on the noncoloops. On any active class the other row is one fixed polynomial ray, so the exceptional product contribution spans at most one fixed dyad.

The homogeneous outer product of the two baseline polynomials has degree (2-r)+(2-s) in two variables, so its span has dimension at most 5-r-s, by counting monomials. Each disjoint active class adds at most one fixed dyad. Thus all noncoloop outer rows span dimension at most

    (5-r-s)+(r+s)=5.

The possible single coloop adds at most one further dimension. This contradicts the native central outer-bank rank lower bound seven. The dimension argument is valid in arbitrary characteristic, including characteristic two. It uses no derivative, interpolation denominator, rational normal curve classification, or assumption on the number of roots of an arbitrary polynomial.

The remaining matched case is physical rather than polynomial: the common size-four class has the exact active endpoint correction bank in each orientation. The two normalized central rank-one corrections and the AC/C-solo and AB/B-solo reciprocal selectors constrain this bank to the common cross space plus one line. If each old part has one nonzero coordinate, compare the nonselected old row in both orientations; the selected extra from the mirror lies in the cross space itself, giving a five-dimensional fullpoint bank containing nine labels, contradiction to capacity eight. If at least one old part has two nonzero coordinates, the six-dimensional fullpoint bank contains at least eleven labels, contradiction to capacity ten. The reciprocal scalar nonvanishing, exact matched support, and old-axis saturated-plane guards are required for these comparisons.
