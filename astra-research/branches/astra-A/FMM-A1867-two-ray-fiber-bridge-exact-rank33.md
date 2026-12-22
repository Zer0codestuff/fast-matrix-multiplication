# A1867 — Two-ray fiber obstruction closes six more three-anchor targets

The exact ordinary rank of the six physical 33-product bridge subtotals with outside slots
`[12,36,83], [13,37,81], [14,38,82], [15,39,80], [16,40,78], [17,41,79]`
is 33 over any characteristic-zero field. The proof does not assume border-rank direct-sum additivity or impose the native factors on a hypothetical shorter decomposition. This leaves ten of the last 28 nonlocal three-anchor targets open, not a global lower bound. No exact 152-product 6³ scheme is produced.

## Three substitutions reduce to a single protected core quotient

In one of the recorded axis orders the physical exterior terms have form
    x⊗y⊗w + u⊗z⊗t + v⊗(λy+b)⊗(μw+νt+c).
Here u,v,b,c lie in old marginals, v,b,u≠0; λ,μ,ν≠0; x is outside the old A; y,z are independent modulo old B; w,t are independent modulo old C. A1865 and A1866 check the bridge using, respectively, elimination in the old spans and independent exact left annihilators.

In any putative decomposition of length at most32, substitute one term along A's x-functional. Since that exterior slice is nonzero, a physical decomposition term with x component exists; quotient by that actual factor, leaving old A injective and sending x to an arbitrary old factor α. Then the B z-functional still sees just u⊗t; substitute one term along its actual factor, leaving old B and y injective. Next apply the fixed quotients B/y and C/t, each injective on its old marginal. These kill the first two corrected exterior terms. The remaining tensor is exactly
    D + v⊗b⊗(μw+c)
of rank at most30. The exterior w-functional on C now reserves a third actual term leaving D+v⊗b⊗η of rank at most29. Quotient A along v, which lies entirely in one component of D. The remaining two rank-ten components each have a concise dimension-eight mode, so BPR [Theorem 4.17](https://arxiv.org/abs/1902.06582) yields rank 20 plus the rank of the only changed block. It suffices to show that block's physical quotient has rank 10.

## Rank 10 of the 8×6×3 quotient by a two-ray bound

This quotient is the sum of two A/B-disjoint sectors of format 4×3×3 sharing C. Their A-slice spaces W₁,W₂ are four-dimensional subspaces of B₁⊗C,B₂⊗C. Let W=W₁⊕W₂. The six quotients have two signed-coordinate representatives with the same argument. In each sector use its five-component quotient map fᵢ from the 3×3 matrices to (Bᵢ⊗C)/Wᵢ. Each sector also has a scalar row test (specified below) on the B factor; its contraction maps Wᵢ onto the fixed C-line c*, with kernel Lᵢ of dimension three. The rows and their image ranks are checked independently in A1866.

A rank-one native matrix in Wᵢ lies in Lᵢ: a nonzero row test would require c=c*, where the map b↦fᵢ(b⊗c*) is injective. Thus Wᵢ is not rank-one spanned. If the full quotient had rank≤9, an enclosing span of its rank-one dyads would be exactly V=W+Kq of dimension 9; dimension 8 is impossible by projection to Wᵢ. Its projections must properly extend both Wᵢ, since the rank-one generators project to rank-one matrices. All nonnative generators can be normalized to have the single quotient coefficient 1 in V/W, hence satisfy the *same* two fixed nonzero conditions fᵢ(bᵢ⊗c)=dᵢ. Two such rays with the same projective c have difference in W of rank at most one, thus in L₁⊕L₂. Every native dyad also lies in L₁⊕L₂. If there are at most two normalized classes modulo this six-dimensional space, their total span has dimension at most eight, contradiction.

**Representative I ([12,36,83]).** Write c=(x,y,z), with primary-sector B=A,B,C coordinates p,q,r (scalars). Its five quotient functions are
    d=(pz, q(x+y), q(z−x), rx, qx+rz).
The primary test is q; the exceptional ray is c*=(1,−1,1). If d₁ or d₂ is nonzero (0-based subscripts), then q≠0. Fix the factor gauge q=1; y=d₁−x,z=d₂+x, and eliminating r forces
    x²+(d₃−d₄)x+d₃d₂=0.
There are at most two possible C rays (also when x=0, with y,z still uniquely determined). Otherwise any nonzero primary row test gives c*. If no normalized term occurs at c*, all tests are zero in that sector, impossible because V contains W₁ with nonzero test. In the other sector the two quotient combinations e₃+e₄ and e₂−e₁−e₄ equal (r−q)(y+z) and (q−r)(z−x). Both vanish at c*, so the same normalized quotient value forces r=q at every c≠c*. For all non-c* atoms both tests therefore vanish, and their pairwise differences lie in L₁⊕L₂. They constitute at most one normalized class, and the c* atoms likewise give at most one.

**Representative II ([15,39,80]).** Use shared C coordinates x,y,z' with z'=x+z in the same primary formula; write z for z' in this paragraph only. The primary sector is now the second sector and has quotient
    d=(pz, qz, (r−q)x, ry, qy+rz−(r−q)x).
Its test is r−q. Set η=d₃+d₁−d₄−d₂=(r−q)(y−z). If d₂ or η is nonzero, normalize r−q=1, so x=d₂,y=z+η and
    z²−(d₃−d₁−η)z+d₁η=0.
Again at most two C rays. Otherwise a nonzero primary test forces c*=(0,1,1), which is the same in old coordinates and must occur. In the secondary sector the quotient contains qx and q(z−y) in **old** coordinates. Both therefore vanish; away from c* they force q=0. Again the non-c* solutions are at most one class, plus at most one at c*.

Thus neither representative has rank≤9. The ten projected native products give rank≤10. This establishes all six original 33 lower bounds via the actual substitutions.

Reproduction: fmm_a1864_small_pencil_rank_one_geometry.py (independent projective rank-one loci), fmm_a1865_bridge_pencil_two_ray_certificate.py (signed-equivalence, normal forms and explicit quadratic identities), fmm_a1866_bridge_exact_normal_forms_projection_replay.py (physical pivots and primary/secondary test hyperplanes). All use the stage-local Python environment and exclusive result files. As a failed alternative, A1863 reports only 23 from its finite common-axis Koszul pilot for the full old 30-core, not an upper bound or a proof concerning all Koszul maps.
