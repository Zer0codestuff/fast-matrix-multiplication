# Incidence core of the two-orthogonal d19 profile

Assume D363's `(20,2,1,9)`, D=ℓ=10, q=2. Label the missing lanes of the orthogonal slots 0 and 1, so their **raw** wrong vectors are `(0,x,x)` and `(y,0,y)` with x,y distinct nonzero rank-one physical dyads and `[x]=[y]≠0` modulo L. Necessity of nonzero and of the distinct raw dyads is D363. Let the mixed raw vector be `(g0,g1,0)`. Its projected wrong syndrome is the third nonzero member of the two-dimensional quotient. Since the raw quotient projects injectively, subtraction of these three vectors gives

    g0+y∈L0,   g1+x∈L1,   x+y∈L2.

In particular the mixed rank-one pair `(g0,g1)` must share A or B, but x and y themselves need not share an input ray. Put

    T0=L0+span(y),   T1=L1+span(x),   T2=L2+span(x)=L2+span(y),
    L'=L+span(x).

Every high wrong tag is in its T lane, and these T's are rank-one generated. Their total dimension is13 and their physical sum is L' of dimension11. They obey precisely

    T0∩T1=0,    T0∩T2=span(y),    T1∩T2=span(x).

Indeed, the sum map from the direct-product of T lanes has two dimensions of kernel, and the two independent evident relations are `(y,0,y)` and `(0,x,x)` (written as a physically vanishing lane tuple, not as the original wrong-coordinate tuple). This also proves there are no additional triple relations. All twelve non-low slots are independent modulo L in the projected opposite-factor span. The three bad slots have a single independent identity difference, on `[x]`: the three trace-zero scalar lifts on the three distinct missing planes have sum `I⊗[x]` (D286 with `e=f=g=[x]`). Thus their whole projected span vanishes modulo L', and the nine raw highs remain independent identity diagonals modulo L'.

Let Hc be the span of actual high wrong tags in T_c. D308 padding gives δ=Σdim Hc−dimΣHc≥2: otherwise a subset of rank-one generators completes physical dimension11 while adding no further overlap, and duplication of those generators gives an exact decomposition with at most 31 terms, or an exact excluded D300 nine-clean high chart with palette sum12. Therefore both independent overlap relations of T must occur already on H, so

    y∈H0,   x∈H1,   {x,y}⊂H2.

The D327 clean-strip lemma modulo L' now excludes `dim Hc≤3` for each c (lower dimensions also follow immediately from strip capacity). Since the sum of T dimensions is13, their multiset is precisely `(4,4,5)` and the corresponding low multiset `(3,3,4)`. Both four-dimensional T palettes are spanned by their actual high tags. The two clean intersection rays, not a common intersection among all three spaces, are the exact incidence data to use from this profile. No mere physical quotient equality may replace x+y∈L2 in a search. There is no global exclusion of this profile yet.
