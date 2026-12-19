# Antisymmetric output further narrows the low-support ρ4 rank31 case

In D100's dimension-seven A-square branch, assume a hypothetical rank31 scalar MM factorization. Let S be the support of u, s=|S|, E=u C⊕⟨v⟩, n the number of first-color A coordinate types on S, and z the number on which v/u varies. Continue with the same block quotient F^31/T, where K=CE⊂T, and where an S-block's local T_i is spanned by constant 1 and w_i=(v/u)|i. Extend the fourth-dimensional physical B input subspace W₀ for uC by the fifth input η. On S scale by u as in D100 so that first A color = p_i(a)·1 and B₁|block = p_i(b₀)·1+η(b)w_i.

## Coordinate-level antisymmetry

A necessary condition is
6 ≤ 2(n+z)−s.
To prove it, inspect each type block and any a in ker p_i. The two correct-color representations have the same image in the block quotient Q_i=F^(r_i)/T_i. The C₀(a)B₀ term is zero there, so C₁_i(a)∈T_i and, if w_i varies, w_i C₁_i(a)∈T_i as well (the B input directions p_i|W₀ and η are independent). The off-color C₁_i(a)B₀_i(b) is zero in Q_i for every b. The B₀_i map surjects onto Q_i, because the first correct-color representation projects surjectively onto the block and the A factor is the fixed scalar p_i.

- On a constant block, C₁_i(a) must be a constant vector, and vanishes if Q_i is nonzero (r_i≥2) by the off-color relation. Any first-color input deviation from p_i can occur only in a physical singleton block. Quotient surjectivity from the other color gives r_i≤2, since its B₁ direction is single.
- On a varying block with ≥3 distinct w_i values, T_i and its w_i-multiplicative preimage intersect just in the constants (because 1,w_i,w_i² independent). The same off-color condition forces C₁_i(a)=0 since Q_i is nonzero. Moreover dim Q_i≤2 by the two B₁ directions, so r_i≤4.
- If exactly two w_i values, T_i is the span of their two level-set indicators; Q_i is the direct sum of those two coordinate subblocks modulo their constants. Deviations C₁_i(a) are constant within each level, and the off-color relation forces the constant zero on every level of multiplicity≥2. Each level has multiplicity≤2, because on that level B₁ is a single fixed linear functional, whereas its quotient has dimension multiplicity minus one and is reached by the second-color output too. Therefore possible deviations live only at singleton levels.

In all cases, possible deviation positions number at most 2 dim(T_i)−r_i. Sum them over i to get 2(n+z)−s. Evaluate matrix multiplication on A inputs and B₁ inputs in W₀ identified by the same four-dimensional coefficient label. At each position outside these deviations, the A₁ coefficient and B₁ coefficient are both proportional to its fixed p_i, so that position contributes nothing to the antisymmetric part. Off S the B₁ input from W₀ vanishes by construction. The correct output maps Λ²F⁴ injectively into the 16-dimensional A⊗W₀ output subspace (characteristic zero), so its image has dimension six and requires at least six deviation positions. This proves the inequality.

In particular n≥8, because s≥23 from the 16-dimensional correct product on W₀ plus the 7-dimensional off-color kernel on S, and n≤7 would give 2(n+z)−s ≤28−23=5.

## Nine or more types tighten the earlier geometric obstruction

If n≥9, the three quadric equations on the coordinate points give the D97 twisted-cubic conclusion, using the no-cover-by-two-planes condition for C_S×C_S. After normalizing on S write C=P≤3(t), E|_S=P≤3(t)+⟨g⟩ with g arbitrary as a coordinate vector (it need not be a polynomial or constant across repeated types). Quotient the output by contributions from Sᶜ. The kernel K_S on S is **the projection of the full K** onto S (a vector is in this kernel exactly if a complement vector can cancel its output). Therefore
K_S = P≤6(t) + g·P≤3(t).
It follows K_S+tK_S⊂P≤7(t)+g·P≤4(t), of dimension at most 8+5=13, irrespective of how g varies inside types. The second-color argument of D92 forces each annihilating output form to be Hankel across the 4×4 block of the matching polynomial A and B₁ roots, giving at most 7+4=11 dimensions. Since the annihilator has dimension at least s−13, this forces s≤24.

Thus **if s≥25, the only possible first-color coordinate count is n=8**, and the antisymmetric inequality gives s≤26 (because n+z≤16). More explicitly s=25 or26 forces z=8, all eight blocks varying. At s=26 all six upper-bounded deviation positions must be used. The rank31 ρ4 dimension-seven-square branch is reduced to s=23,24,25,26 with these restrictions. This is still not a rank32 result.
