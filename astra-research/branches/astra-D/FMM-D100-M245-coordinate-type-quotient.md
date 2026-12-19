# Coordinate-type output quotient: ρ4 with C-square dimension7 requires kernel support ≤27 at rank31

This excludes the full-support dimension-seven-square branch and the nearly full-support versions. It does not settle rank31 overall.

Use D94 ρ4 equality (dim L=6, E=J has dimension5, dim CE=11), write E=uC⊕⟨v⟩ with u generating the one-dimensional common kernel, and let S=supp u, s=|S|. Suppose the evaluated square C_S² has dimension7. If S is proper, this dimension is automatic: dim(u C²+E)=8 by the cyclic equality structure in D94, and E∩F^S=uC (the extra v is nonzero off S because E has full support at rank31), so dim u C²=7. For the proof of E full support: W from the correct-color products C₁ E supported there has output rank20, and CE is an 11-dimensional subspace of its kernel there, forcing support ≥31.

Divide the B families by u on S and compensate by W, making E|S=C_S plus the extra vector v/u. Outside S do not rescale. The first four physical B₁ input directions now induce the same coordinate labels as the four first-color A directions, because they are uC.

Partition S by distinct affine first-color A coordinate tuples p_i (normalized C contains 1), with n types. For each type i, the restrictions of B₁(v) lie in the two-dimensional span of the block-constant vector and the extra template (v/u)|i. The number of independent extra templates beyond constants is z≤n. Partition Sᶜ by its own first-color A tuple; let n_out be the number of these types, at most 31−s. There only the single extra physical B₁ direction η (the fifth coordinate) contributes, as uC vanishes off S. The fixed extra vector cannot vanish identically on any nonempty block, since E has full support.

Let T be the direct sum of the above block-local B₁ spans, dimension n+z+n_out. The off-color kernel K=CE is contained in T because each first-color A functional is constant on its own type. Also K=ker W because both dimensions are 11. Thus the quotient output by W(T) is naturally
F^31/T = ⊕_blocks (physical block)/(local B₁ span),
of dimension 31−n−z−n_out.

For each summand, its projection from the original output tensor A⊗B can be read using either correct-color identity. The first-color version factors through p_i(a) times a B-linear map (C₀ is constant on the type). The second-color version factors through the corresponding B₁ span, spanned by p_i on the first four directions plus η for i in S, and just η outside. Thus its dual embeds in
span(p_i⊗p_i, p_i⊗η) for i in S, or span(p_i⊗η) outside;
for a type where the two B₁ templates are proportional the actual subspace can be smaller. The sum of **all** these dual spaces lies in the sum of the 7-dimensional span of p_i⊗p_i on S (dual to C_S² evaluation) and the at-most-four-dimensional A*⊗η. Consequently
31−n−z−n_out ≤ 11, i.e. n+z+n_out≥20.

If s≥28, then n_out≤3 and z≤n imply n≥9. The 7-dimensional square gives three quadrics through those n distinct A-coordinate points. D97's geometric reasoning applies already for n≥9, strictly more than the eight-point proper complete-intersection bound. Two-plane covers are excluded by C_S×C_S no zero divisors (uC is in the physical E), and in the sole-line case with at most four residual points choose a plane containing the line and one residual point; a second plane can contain the remaining at most three points, again a forbidden cover. Thus X lies on a twisted cubic, giving a degree≤3 polynomial A code on S and the matching four physical B₁ polynomial inputs supported on S.

Now quotient output by W(F^{Sᶜ}) exactly as in D92. The kernel K_S has dimension at most11, contains polynomial degrees0–6, and K_S∩tK_S contains degrees1–6, six independent evaluations. Its sum with tK_S has annihilator dimension at least s−22+6≥12. The second-color identities make every associated output form Hankel on the matching 4×4 subtable, permitting at most 7+4=11 dimensions. Contradiction.

Hence this rank31 branch has s≤27 (necessarily dim C_S²=7). If s=27 and the complement's output image has dimension≤3 rather than its maximal 4, the same count gives an additional margin: when n≥9 it rules out that case too. The full-support branch with dim C²=8 is addressed separately by D98/D99. This analysis proves no general rank32 lower bound; low-support ρ4 and ρ3/N=0 remain open here.
