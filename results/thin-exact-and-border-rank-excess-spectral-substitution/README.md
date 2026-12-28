# Polynomially stronger thin matrix multiplication rank-excess lower bounds, including the critical width

**Theorem (28 December 2026; conditional on the cited 2026 spectral inputs).** The additional rank-excess bounds and their exact fixtures have been independently audited. The recent cited spectral inputs are separate preprints, not re-proved in this note. Pure ordinary scalar bilinear matrix multiplication over fields. The quantitative new lower bounds are consequences of the named 2026 spectral inputs below, not new unconditional proofs of those inputs. No ordinary exponent, arithmetic-work, hardware-performance, rounding, verification, or practical crossover claim.

## Results and direct priors

Let a,b,c be integer dimensions, a >= b >= c >= 2. Write A=ln a, B=ln b, C=ln c. In the thin range C <= AB/(A+B), put B_* = AC/(A-C). Let R_F denote exact tensor rank over a field F, and BR_geo denote geometric border rank over its algebraic closure.

**Theorem (conditional on the named recent spectral results).** Uniformly in the thin range, every field satisfies

    R_F(a,b,c) >= ab + a exp(B_*)/(256 C),                    (1)
    BR_geo(a,b,c) >= ab + c^4/(256 C).                        (2)

The real-valued right sides may be rounded up. In particular with a=b=N and c=floor(N^beta), any fixed 0<beta<=1/2, the new exact-rank excess has order at least N^{1/(1-beta)}/ln N and the border-rank excess at least N^{4beta}/ln N. At the square-root-width threshold both give N^2 + Omega(N^2/ln N), ruling out a polynomially small excess over the flattening leading term even for geometric border rank. This does **not** preclude a ratio tending to 1, does not prove a work-log-power lower bound, and does not establish any new ordinary exponent or dual exponent (the cited recent preprints supply those comparisons).

More precisely at fixed beta, choosing the optimized constant logarithmic crop yields the certified-asymptotic lower contributions

    R_F(N,N,floor(N^beta)) - N^2
      >= (exp(-2)(1-beta)^3/beta^2 + o(1)) N^{1/(1-beta)}/ln N,
    BR_geo(N,N,floor(N^beta)) - N^2
      >= (exp(-2)/(4 beta) + o(1)) N^{4beta}/ln N.

At beta=1/2 both displayed constants are exp(-2)/2. These constants optimize the stated single-crop/single-mask choices to leading order, not the global optimal excess. Exact rank is distinct from border rank and arithmetic work.

Classical primary: Landsberg, arXiv:1206.1530v2 Theorem 1.1 uses exact substitution and Koszul flattenings to give n^2 + (2-o(1)) n k for growing k=n^beta over C. Its additive exponent 1+beta is strictly below 1/(1-beta) by beta^2/(1-beta) for every fixed positive beta. The older Koszul border lower 2nk-k does not beat n^2 in this range. See also Landsberg–Michałek, "A 2n^2-log_2(n)-1 lower bound for the border rank of matrix multiplication" (2018), border substitution + Koszul flattenings. Do not claim a new substitution principle or that those square lower bounds change. The new excess does not compare the absolute lower bounds at small dimensions, where classical bounds can win.

Named spectral inputs: Virginia Vassilevska Williams, *The exponents for rectangular matrix multiplication are also tight*, https://people.csail.mit.edu/virgi/rectangularmultopt.pdf, Theorem 1, Lemma 3, Section 4 (especially 4.1 finite format over all fields); this preprint depends on the OpenAI November 24, 2026 spectral lower-bound argument. Also Baitian Li, arXiv:2611.04175v1, Theorem 2.8 (semi-superadditivity of spectral points). Its Theorem 2.11 already prices partial multiplication by support volume; we use its asymmetric spectral point theorem with two equal, not all equal, wire exponents. We claim the additive-excess bounds and their combination with exact and border substitution, not those underlying results.

Upper comparators: Przemyslaw Uznanski, *Thin Matrix Multiplication in O(N^2) Time*, 16 December 2026, https://raw.githubusercontent.com/izulin/thinmatmul/main/main.tex lines 134-139, 1640-1645 and the border threshold theorem: fixed beta<1/2 exact rank <= N^2(1+O_beta(N^{-lambda_beta})), lambda_beta positive; exact O_beta(N^2) arithmetic; border rank <=(2+o(1))N^2 at beta=1/2. Our theorem forces lambda_beta <= 2-1/(1-beta) for any such power estimate. Tunc, hexagon:2612.03138v1, gives constant-factor rank for all strict thin rectangles; Lee, arXiv:2612.07975, is an earlier smaller-width constant-factor bound. No claim to improve their upper bounds. The known conditional exponent lower at thin shapes is just ab; the new bound is additive above ab.

Fresh arXiv/GitHub/2025–26 direct prior gate on 28 December examined the above sources, classical rank-substitution papers, current thin-rank papers, and search terms "thin matrix multiplication rank excess", "rectangular matrix multiplication border substitution", "width fourth rank excess", and "tensor rank minus flattening rank monotonic". No equal-scope additive lower was found in that gate; this is not a priority guarantee.

## 1. Exact defect monotonicity under restrictions of the two opposite legs

For a tensor T in U ⊗ V ⊗ W with first flattening rank d, restrict the ambient U to its support, so dim U=d. Let T' arise by arbitrary linear maps on V and W alone, its first flattening rank q. Then

    R(T) - d >= R(T') - q.                                 (3)

Proof: take any exact rank-r decomposition. Since its U-vectors span U, choose d of them forming a basis and order these first. Let alpha_1,...,alpha_d be the dual basis in U*. The linear map induced by T' on U* has image dimension q, so choose q of the alpha_i whose images form a basis of that image. Restrict its input to their span. This removes d-q of the original d independent product terms, because every omitted basis coordinate is identically zero on that span; the remaining extra r-d terms are retained without assumptions. The result is equivalent to T' since the restricted U* map identifies its image isomorphically (the unused kernel of the original first-mode map can be dropped). Thus R(T') <= r-d+q. All steps are exact linear algebra over F.

For MM(a,b,c) the first flattening rank is ab. Taking a physical a' x b' block in the first coefficient matrix by restricting the two opposite legs (keep matching b' rows of B and a' rows of the output dual, all c columns) gives first rank a'b'. Therefore, for any a'<=a, b'<=b,

    R_F(a,b,c)-ab >= R_F(a',b',c)-a'b'.                      (4)

No claim (3) for border rank is being made.

This also gives the exact batch version: for M independent identical products of shape (a,b,c), the first rank is M ab. Restrict the two other legs in each block to the same crop independently, keeping disjoint batch variables. The first rank becomes M a'b'. A single spectral point for the crop (the contact point below) adds over the M disjoint copies; alternatively the rank upper for the crop is bounded by the same spectral value. Consequently the additive exact lower contribution proved below is multiplied by M. This applies to a single jointly optimized decomposition of all M products, not merely separate product algorithms. No analogous batch border claim.

## 2. Quantitative exact excess, all thin rectangles

Use VVW's contact-tripod lower: for positive log dimensions x,y,z in the nonflat region (the smallest exceeds the harmonic mean of the other two),

    ln R_F >= (xy+xz+yz)^2/(4xyz)
             = x+y + (xy-z(x+y))^2/(4xyz).                  (5)

In the flat region the largest two logs give an unconditional flattening bound. This is the finite-format statement in Section 4.1 of the direct primary; natural logs are equivalent by homogeneity.

Set L=ln 2, b'=floor(exp(B_*)/2), B'=ln b'. Since C>=L, A>=2C (by the thin hypothesis and A>=B), we have C<B_*<=min(B,2C) and 1<=b'<=b. The floor implies b'>=exp(B_*)/4 since exp(B_*)/2>=1. Put D=B_*-B'>=L. If B'>0 and the cropped shape (a,b',c) is nonflat, its excess in (5) is

    Delta = (A-C)^2 D^2/(4 A B' C) >= A L^2/(32 C^2)
          >= L^2/(16 C).

Here A-C>=A/2, B'<=2C. Thus R_F(a,b',c)-ab' >= ab'(exp(Delta)-1) >= ab'L^2/(16 C).

If B'=0, flattening on the a,c leg gives excess a(c-1)>=ab', stronger. If B'>0 and the cropped shape is flat, B'<C: otherwise C is the smallest, and C>B'A/(A+B') because B'<B_*. In the remaining flat case B'<=AC/(A+C). Write rho=C/A<=1/2. Then C-B'>=max(L-C rho/(1-rho), C rho/(1+rho)). If C rho/(1-rho)<=L/2, the first is >=L/2; otherwise the second exceeds L(1-rho)/(2(1+rho))>=L/6. Hence flattening on a,c gives excess ab'(exp(C-B')-1)>=ab'L/6>=ab'L^2/(16 C). This covers all branch orderings, including c=2.

Combine (4), b'>=exp(B_*)/4, and L>=1/2 to obtain (1). For M identical products the crop has a spectral point attaining its nonflat price or a flattening price in the flat branch, so additivity proves the batch statement in Section 1 with M times the lower contribution.

For the optimized fixed beta asymptotic choose b'=floor(exp(B_*-2)), a=N, c=floor(N^beta). Then beta_N=C/A tends to fixed beta, B'=B_*-2+o(1), and b'>c for sufficiently large N. The crop is nonflat. Expand Delta= (A-C)^2(4+o(1))/(4 A B' C) = ((1-beta)^3/beta^2+o(1))/A. Also ab'=(exp(-2)+o(1)) N^{1/(1-beta)}. The inequality exp(Delta)-1=(1+o(1))Delta proves the stated constant. No upper estimate on actual excess follows.

## 3. Border substitution and a coordinate mask without a Borel assumption

All statements in this section are over the algebraic closure k of F, of arbitrary characteristic. For a concise-first-mode tensor T, dim U=d. If its geometric border rank is r, for every integer 1<=q<=d there exists a q-plane L in U* such that the restriction T|_L has geometric border rank at most r-d+q.

Here is an incidence proof of the standard border-substitution statement. In the affine vector space of tensors and the projective Grassmannian of q-planes consider the locus of (S,L) for which BR_geo(S|_L)<=r-d+q. This is closed: on each Grassmannian coordinate chart the restriction map to the fixed q-dimensional coordinate space is regular, and the geometric border-rank sublevel is closed by definition; the condition is independent of basis of L. Projection to the tensor affine space is closed since the Grassmannian is projective. Every rank-at-most-r tensor S concise in the first mode belongs to the projection by choosing d independent first-mode coefficient vectors, restricting to any q of their dual basis elements and killing the other d-q summands. Since the full-flattening-rank locus is open and T is concise, T belongs to the closure of rank-at-most-r tensors with that property, proving the claim. This proof includes the q endpoints and uses no limiting dual basis with a pole.

Apply this to MM(a,b,c), with d=ab. Use the actual trilinear form

    T(X,Y,Z)=sum_{i,j,k} X_ij Y_jk Z_ki.

The row/column torus X_ij -> t^{i b+j} X_ij, Y_jk -> t^{-j} Y_jk, Z_ki -> t^{-i b} Z_ki preserves T (zero-based indices). Its weights i b+j on the X-input coordinate vectors are distinct. Acting on L by this torus and compensating Y,Z preserves the border rank bound. As t tends to zero algebraically, the Grassmannian limit is a coordinate q-plane. Explicitly, in a matrix whose columns form a basis of L, process rows by increasing weight and select the greedy independent pivot rows. Normalize the q x q pivot submatrix to identity by a column basis change. Each nonpivot row has coordinates only in pivots of strictly smaller weight; thus scaling the rows and multiplying each column by t^{-weight(pivot)} is a regular family at zero with identity pivot rows and zero other rows. It gives the same subspaces for t nonzero. Closedness of the restriction border-rank sublevel then proves existence of a coordinate mask E of exactly q distinct pairs (i,j), whose mask tensor

    T_E(c)=sum_{(i,j) in E,k in [c]} X_ij Y_jk Z_ki

obeys BR_geo(T_E(c))<=r-ab+q. No assumption on row or column degrees.

## 4. A balanced contact spectral lower for EVERY mask and the thin border excess

Let q>1 be the number of mask edges, C=ln c>0. Assume q<c^4; write u=(ln q)/2, so 0<u<2C. For a spectral point phi with MM wire exponents theta_a,theta_b,theta_c, split T_E by row i. Nonempty row tensors are exactly MM(1,d_i,c) up to renaming/discarding unused variables, with d_i the number of edges in row i. They have disjoint X and Z coordinates and a common Y bank. Li, Theorem 2.8, iterated with theta_a>0, gives

    phi(T_E) >= c^{theta_c} (sum_i d_i^{theta_b/theta_a})^{theta_a}.      (6)

Choose over any finite field the contact tripod of VVW Lemma 3 with weights (u,u,C), and optimize as in its Section 4: for S=u^2+2uC, P=u^2 C take positive inverse arm lengths t_i = S-2P/a_i with (a_1,a_2,a_3)=(u,u,C). Positivity is immediate from 0<u<2C (t_1=t_2=u^2, t_3=u(2C-u)); hence the first two arms are equal. The corresponding normalized wire exponents are theta_a=theta_b>0. The value 2u theta_a + C theta_c is exactly S^2/(4P). This uses the spectral construction, not just the numerical exponent formula whose symmetrization alone need not supply a spectral point. Therefore (6), sum d_i=q, and exact expansion imply

    ln phi(T_E) >= ln q + (4C-ln q)^2/(16 C).                  (7)

This is the promised mask bound regardless of the graph or its degree concentration.

For clarity on fields: (7) holds uniformly over every finite field. Every exact rank decomposition of a fixed tensor power of the 0/1 mask over an arbitrary field has its finitely many coefficients in a finitely generated integral subring; reduce modulo a maximal ideal with finite residue field, as in VVW Section 4.1 and OAI November24 Lemma 2.5. The identities remain true. The same quantitative lower (7), multiplied by the power, applies because spectral points are multiplicative and the bound is independent of the residue field. Thus the asymptotic rank of the mask over k is at least the exponential of (7). Geometric border rank dominates asymptotic rank: if a tensor S is in the geometric closure of rank <=r tensors, its k-th tensor power is in the linear span of k-th powers of such tensors (polynomial map, closed linear span). That span has dimension at most binom(D+k-1,k) for fixed ambient dimension D (coordinates indexed by multisets), so rank(S^k)<=poly(k) r^k. Taking roots gives the asserted domination in any characteristic. This standard argument explicitly avoids treating the ordinary rank decomposition of a limit as exact.

Under the thin hypothesis A+B>=4C by harmonic <= arithmetic. Thus ab>=c^4. Choose q=floor(c^4/2) (c>=2 gives q>1). In (7), 4C-ln q>=L and q>=c^4/4. Combining (7) with Section 3 gives

    BR_geo(a,b,c) - ab >= q (exp((4C-ln q)^2/(16C))-1)
                     >= q L^2/(16 C) >= c^4/(256 C).

This proves (2). For c growing the choice q=floor(exp(4C-2)) instead gives q=(exp(-2)+o(1))c^4, gap (4C-ln q)^2/(16C)=(1+o(1))/(4C). At fixed beta this yields the stated sharper lower constant. At the critical threshold with c=floor(sqrt N), c^4=N^2(1+o(1)), so border rank excess is Omega(N^2/ln N).

## Reproduction and scope

The standard-library Python fixture uses exact finite-field elementary row operations, projection dual-basis identities, literal tensor coefficient checks and Laurent torus pivot limits; exact rational contact optimization and base-2 exponent inequalities. It checks finite examples of the algebraic mechanisms, not the full VVW/Li proofs or geometric border-rank incidence theorem. Run bash replay.sh. The stored JSON is the byte-identical reference.

A failed route was attempting the exact crop lower directly for border rank by using a varying dual basis: its complement coordinates may have poles, amplifying vanishing errors. Sections 3–4 deliberately use projective incidence, closedness and a spectral mask valid for every coordinate set, so this issue is absent. No stronger asymmetric border bound (1) is claimed.
