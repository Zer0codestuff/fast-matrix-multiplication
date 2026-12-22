# F354 — Exact rank additivity on local shift stencils, and the stretched active pencil

Two independent deltas beyond F350 and F353, both in fixed-width matrix-product restrictions. First an exact-rank lower with *no* hypothesis that the common image has codimension one yields direct-sum exact rank equality on these simplex stencils. Second, on the variable-stretched 3-slice family \((x^L,y)^{d+1}\), the two **nonidentity** slices have an explicit complete Kronecker type, giving an additional exact product lower for the full three-slice target. The results are over the native real/complex fields. No claim follows for arbitrary direct sums or for the unrestricted square exponent.

## 1. Exact identity-with-nilpotent-ideal rank lower through every image codimension

Let \(T=(I,X_1,\ldots,X_q)\) on D coordinates over an infinite field, and set
\[
  H=\sum_j{\rm im}\,X_j,\quad K=\bigcap_j\ker X_j,\quad
  \rho=\operatorname{rk}(\text{a generic linear combination of the }X_j).
\]
If **\(K\subseteq H\)**, then
\[
                      \operatorname{R}(T)\ge2D-\rho .
\]
This need not be tight for arbitrary \(X_j\). Proof: separate an exact r-term tape into p terms pure on the identity scalar and all \(r-p\) terms active on the nonidentity slices. Their factor matrices are \(U_p,V_p\) and \(U_a,V_a\) as in F353. We have \(W=\ker V_a\subset K\subset H\subset {\rm im}\,U_a\). The identity on W is contributed solely by the p pure terms, so \(W\subset{\rm im}\,U_p\) too. Since \({\rm im}\,U_a+{\rm im}\,U_p\) spans all physical outputs by the identity,
\[
   \operatorname{rk}U_a+p-\dim W\ge D .
\]
Choose a generic linear combination of the nonidentity slices simultaneously of rank \(\rho\) and with all active diagonal factors nonzero. Its rank by Sylvester is at least \(\operatorname{rk}U_a+\operatorname{rk}V_a-(r-p)=\operatorname{rk}U_a+D-\dim W-r+p\ge2D-r\). This removes the equality-case detour of F353 and uses the pure terms' shared contribution to the intersection explicitly. If \(K\not\subseteq H\), the same proof subtracts at most \(\dim(K/(K\cap H))\) from the lower, and one must not ignore unused scalar spectators.

**Shared-scalar direct sum of simplex algebras.** Consider any number of F349 simplex stencils with the same q linear scalar variables and the same identity scalar (the first tensor dimension stays q+1), but possibly different positive d. Their physical domain/codomain coordinates are disjoint. For each block, its common kernel is top homogeneous degree H_i, contained in the span of images, and any nonzero linear combination of shifts has rank \(D_i-H_i\). These facts add blockwise, so the exact rank of the shared-scalar direct sum is \(\sum_i(D_i+H_i)\), matched by independent F353 ray algorithms. Its minimum border is \(\sum_i D_i\) by the identity and independent approximations. This is not a general tensor direct-sum theorem; note even the scalar leg is shared here. If all positive d are the same, F350's **module** gradient argument with one residue generator per block gives sharp \(\varepsilon^{-d}\) min-count conditioning, because the near joint profiles can collide across the blocks but the reduced fiber argument already accommodates such coincidences. Independent Newton upper matches. For different d only the counts are asserted in this note.

## 2. A complete active two-slice type for the stretched 3-slice family

For integers \(L\ge1,d\ge1\), consider 
\[
 {\cal A}=\mathbb K[x,y]/(x^L,y)^{d+1},\qquad D=L\binom{d+2}{2},\qquad
 X=M_x,\quad Y=M_y
\]
from F350. The active pencil \(zX+Y\) has, **before removing unused legs**, the following Kronecker structure:

* \(d+1\) right minimal indices zero (common kernel, no other right blocks);
* one left index zero and one of every positive index \(1,\ldots,d\);
* regular finite blocks at \(z=0\) of each length \(j=1,\ldots,d+1\), with multiplicity \(L-1\) each; no other finite or infinite regular blocks.

Proof: regard the cokernel as a module over \(\mathbb K[z]\). Multiplication by \(zx+y\) on the quotient \({\cal A}[z]\) has cokernel
\[
 \mathbb K[z,x]/(x^L,zx)^{d+1}
  =\mathbb K[z,x]/(x^{L(d+1-j)+j}z^j:0\le j\le d+1).
\]
The sign of \(zx\) is immaterial. Sort by x degree. Degrees \(i<d+1\) each give a free summand. For \(d+1\le i<L(d+1)\), the module summand is \(\mathbb K[z]/z^j\) for the least j with \(i\ge L(d+1-j)+j\); each j from 1 to d+1 occurs exactly \(L-1\) times. Higher x degrees disappear. Thus all finite elementary divisors as stated follow from the Smith/Kronecker relation. Rank of X alone equals the normal rank \(D-d-1\) (its kernel has one rightmost monomial in each y-degree row), so there are no regular elementary divisors at infinity.

The common kernel of X,Y is \(d+1\)-dimensional, given by these same rightmost monomials: on the row \(y^j\), the last exponent is \(L(d+1-j)-1\), and raising y sends it outside the next allowed row. This exhausts nullity over the rational function field, giving only constant right directions. In the cokernel the free basis can be chosen \(1,x,\ldots,x^d\); the dual left-kernel polynomial row indexed by \(0\le e\le d\) sends \(x^i y^j\) to \((-z)^j{\bf1}_{i+j=e}\). All \(\mathbb K[z]\)-linear functionals on the cokernel factor through its free basis, so those rows form a polynomial basis of the left kernel. They have disjoint ordinary-degree supports, and each includes the coefficient of \(y^e\), achieving degree e. No nonzero combination can cancel a leading entry across those disjoint supports; the displayed basis is minimal with degrees \(0,\ldots,d\). Finally the common image span is the augmentation ideal, codim1.

Remove the unused constant input/output groups (L0 blocks): the active dimensions are \((D-1)\times(D-d-1)\), with d positive left blocks and no right ones. The ordinary exact rank formula [Sumi–Miyazaki–Sakata, §4](https://arxiv.org/pdf/0808.1167) gives
\[
 \operatorname{R}(X,Y)=D-1+d(L-1).
\]
Thus the full three-slice stencil \((I,X,Y)\) has
\[
       \operatorname{R}(I,X,Y)\ge
       \max\{D+d+1,\ D-1+d(L-1)\}.
\]
The first term is §1 (\(\rho=D-d-1\)); the second is restriction. In particular at large L this improves substantially on D plus a constant. These are lower bounds on the full T, **not** a matching full exact rank formula for stretched simplex.

As a quantitative comparison, by F345 the active pencil's complex conditioning frontier has no singular mixed-pair band (all positive singulars have one orientation), starts at \(D-1\), and thereafter is set by the regular list above. For \(L\ge3\), at the original 3-slice minimum count D the active pencil has just one spare product and complex exponent \(d/(d+1)\); the same is attainable and sharp over R by the equal-top-length plateau in F342 (all its remaining regular eigenvalues are real zero) plus exact standalone singular blocks. In contrast the full three-slice T at D has the much larger exponents from F350. This is a comparison at the same cap; it is not an assertion that all other real slice restrictions follow the active-pencil rate.

## Verification and prior

Replay `python3 f354-replay/verify_direct_sum_and_stretched_active_type.py` checks exact structural ranks on shared-scalar direct sums, integer polynomial left kernels, active finite elementary divisors via independent truncated-jet matrices over small primes, and rank at infinity. Primary prior [Sumi–Miyazaki–Sakata](https://arxiv.org/abs/0808.1167) supplies the classical Kronecker exact rank formula, not this active list or the shared-scalar local argument. No linear-circuit, actual full floating-point, or general direct-sum claim. No publication.
