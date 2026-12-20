# A905: the tied quartet cannot save a product with one uncolored atom

Keep the quartet of A891 and the intrinsic disjoint U_i,W_i with
the V relation among the four colors. Suppose an exact formula
has one atom x⊗v⊗y whose V factor is outside the four original
color spaces (other terms grouped by color). Then it has ≥60
terms, arbitrary exact rational factors; all lemmas extend to
any field given the same canonical quartet geometry.

## Corrections have one common off-channel dyad

Use the canonical direct V coordinates 0,1,2. Write v with
coordinates v_i in those three spaces. If Y_i denotes the tensor
of color-i atoms in the common abstract Mat3 coordinates, put
G_4=Y_4−P_4. The three equalities after adding the exceptional atom
give Y_i=P_i−σ_iG_i, where G_i=G_4+x⊗z_i⊗y with z_i=σ_i v_i,
and z_4=0. Thus absolute signs do not matter in the rank bounds,
and all differences change only the same x,y dyad. A value of z_i
occurs at most twice: if three agree and include z_4, v lies in
the remaining ordinary color; if z_0=z_1=z_2, v lies in color 4.

Let S_U^+,S_W^+ be the spans of the unions of the G_i supports,
of dimensions u,w. They include x,y since at least two parameters
differ. Quotienting by x gives identical U projections for all
G_i, whence their U dimensions are u−δ_Ui with δ_Ui∈{0,1};
δ_Ui=1 means x is outside the U support of G_i. Likewise for W.
If δ_Ui=1 and z_j≠z_i, contract against a linear functional
vanishing on supp_U(G_i) and taking x to 1. Its contraction of
G_j is (z_j−z_i)⊗y≠0, so δ_Wj=0. Therefore deficiencies in both
modes occur only at one common parameter value, and then at
most twice. If deficiencies occur in only one mode there are at
most four. In either case D=Σ(δ_Ui+δ_Wi)≤4.

## The only possible equality profiles

Write l_i=dim(supp_U(G_i)∩U_i), m_i for W analog. Since all
supports lie in S_U^+, S_W^+, directness of the four cell spaces
implies Σl_i≤u, Σm_i≤w. A903's two restriction lower bounds for
each color, with the full table L, yield

  2(Σ R(Y_i)−60)
    ≥ 4(u−Σl_i)+4(w−Σm_i)−D+Σ[Δ(l_i)+Δ(m_i)],

where Δ=(0,0,2,3,3,3,3). If the complete formula has ≤59 terms,
Σ R(Y_i)≤58. This forces equality, D=4, Σl_i=u, Σm_i=w,
and l_i,m_i∈{0,1}. Both individual restriction bounds must be tight.
Their differences, summed over the four colors, give

  6(u−w)=Σδ_Ui−Σδ_Wi.

If all four deficiencies occur in one mode, this is impossible.
Hence there are exactly two colors with the same parameter and
both deficiencies, the other two having none. Now u=w=d and
l_i=m_i for each i, as follows also by equating the two bounds
cellwise. All active cells (l_i=m_i=1) must accordingly have
R(Y_i)=15+d−δ_Ui−4.

Independently any active cell costs ≥14: choose the W projection
onto W_i with correction image contained in its one-dimensional
intersection with W_i. After eliminating its U quotient pivots
there are at most d−δ_Ui dyads in that projected correction, and
at least d−δ_Ui−1 terms were eliminated. Subtracting the correction
gives P_i, so R(Y_i)≥15+(d−δ_Ui−1)−(d−δ_Ui)=14.
Thus if d≤3, neither deficient cell can be active, forcing d≤2
by the saturated intersections. Then no nondeficient cell can
be active either, contradicting d≥1. Consequently d=4 and all
four cells are active.

## Rule out the last profile

Let G_* be the shared correction of the two deficient cells.
It has three-dimensional W support inside S_W^+, containing
the two distinct intersection lines of the deficient cells.
S_W^+ is the direct sum of all four cell lines, so at least one
of the other two cell lines, in cell j, is not in supp_W(G_*).
Then supp_W(G_*)∩W_j=0. Project to W_j identically on W_j
but killing supp_W(G_*). Since G_j differs from G_* by just one
rank-one term, this projects G_j to a tensor of rank at most one.
Before that projection eliminate the three U quotient pivots of
G_j, exactly as in A899. The projected presentation therefore
requires R(Y_j)≥15+3−1=17, whereas equality demanded 15.
Contradiction.

Thus any 59-term formula for the A891 quartet needs at least two
genuinely uncolored V factors. This does not exclude larger
uncolored bridges, helpers, or rank 312 globally.
