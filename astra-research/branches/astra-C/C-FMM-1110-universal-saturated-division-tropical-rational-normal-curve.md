# C1110. The universal pair potential is a tropical projective line

C1109's unique pair potential in a saturated seven-term formal approximation of any nonsingular \(4\times4\times4\) tensor has the tropical four-point property: for every four different labels \(i,j,k,l\),
\[
  \min\{p_{ij}+p_{kl},\,p_{ik}+p_{jl},\,p_{il}+p_{jk}\}
\]
is achieved at least twice. Consequently, in a suitable auxiliary valued field, it is the pair-determinant valuation table of an actual projective line configuration (with column scales). Both higher determinant tables of the division tape are exactly those of its quadratic and cubic Veronese images at the valuation level. This is a tropical structure theorem; it does not assert equation-level projective equivalence of real columns, split the original division algebra, or preserve the original residue field in the auxiliary configuration.

**Proof.** Choose two labels \(a,b\) outside \(i,j,k,l\). The three actual \(4\times4\) determinant products in the Plücker relation with common pair \(ab\) have valuations
\[
  D(abij)+D(abkl),\quad D(abik)+D(abjl),\quad D(abil)+D(abjk).
\]
Using \(D(J)=\sum_{P\subset J}p_P\), subtract their identical \(2p_{ab}+\sum_{v\in\{i,j,k,l\}}(p_{av}+p_{bv})\). Their minima obey the ultrametric cancellation rule, giving the assertion, including characteristic two. No separate valued-projective-line theorem is needed.

For explicit realization, pick one of the labels 0 and put \(q_{ij}=p_{ij}-p_{0i}-p_{0j}\) for the other six. The four-point rule with 0 implies the minimum of the three \(q\)'s is repeated on any triple; this is exactly the hierarchical valuation rule for level differences. Allow an auxiliary infinite coefficient field and rational powers of a formal parameter (all exponents are rational with a common denominator). Construct six Laurent levels \(t_i\) with pair difference valuations \(q_{ij}\): partition labels at each attained exponent by the equivalence relation \(q_{ij}>e\), assigning distinct coefficients at the first splitting exponent within each current part, and descend the finitely many levels. Distinct choice at their first divergent part gives exactly \(q_{ij}\). Use projective columns \(v_0=(0,1)\), \(v_i=\varepsilon^{p_{0i}}(1,t_i)\). Their determinants have valuations precisely \(p_{ij}\). The \(m=2,3\) rational normal curve columns in the degree-\(m\) binary monomial basis have Vandermonde determinants \(\prod_{i<j}\det(v_i,v_j)\) on \(m+1\) columns, including an infinity column by expansion or homogeneity. This recovers exactly the respective tables \(K,D\) of C1109.

An explicit formula for the unique potential can be useful. With \(Z=\sum_{I:|I|3}K(I)\), \(Z_i=\sum_{I\ni i}K(I)\), \(Z_{ij}=\sum_{I\supset\{i,j\}}K(I)\), one has a total pair sum \(P=Z/5\), incident sums \(L_i=(Z_i-P)/4\), and \(p_{ij}=(Z_{ij}-L_i-L_j)/3\). These denominators refer only to rational-valued valuations, not to the arithmetic field. They follow by counting appearances of each pair in the indicated triple sums.

## Primary comparison

The rank-two tropical Grassmannian and its four-point/tree interpretation are classical: [Speyer–Sturmfels, *The Tropical Grassmannian*](https://arxiv.org/abs/math/0304218). The monomial pair-product formula for Veronese Grassmannian maps is explicitly in [Caminata–Giansiracusa–Moon–Schaffler, *Point configurations, phylogenetic trees, and dissimilarity vectors*](https://arxiv.org/abs/2005.02629), Propositions 4.3–4.4. The new interface here is the **division-tensor forcing** in C1109/C1111: saturated formal bilinear formulas necessarily yield that shared pair potential, all their wedge/quadruple valuations are its higher dissimilarities, and the pole vector is its negative incident-degree vector. It is not a new Veronese or four-point formula, nor a verified priority claim.
