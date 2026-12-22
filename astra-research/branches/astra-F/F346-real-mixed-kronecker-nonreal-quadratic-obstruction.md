# F346 — A nonreal regular root doubles the minimum-count pole of a real mixed pencil

Let T be a concise real square \(D\times D\) two-slice tensor. Its Kronecker form has \(b\ge1\) pairs of positive singular blocks (b of each orientation) and a regular summand \(xI+yJ\) with at least one nonreal eigenvalue. Any length-\(D\) native real tape within Frobenius bias \(\varepsilon\) has **\(\Gamma=\Omega(\varepsilon^{-2})\)** in max-atom norms, or no such approximating sequence exists. This lower does not require the singular block sizes to agree, the approximants to follow the canonical support, or any spectral descriptions of the perturbed regular subblock beyond convergence.

**Sharp case.** If the regular summand decomposes over R into at most b real cyclic invariant summands, then \(D\) is the native real border count and the min-count amplitude is \(\Theta(\varepsilon^{-2})\). One suffices whenever J is cyclic. Over C at the **same** D the sharp exponent is 1 by F345, regardless of those regular multiplicities. With actual isolated RNE, exact pre/post linear maps and native-field unit balls (F327), the sharp fixed-count exponents are therefore \(1/3\) real vs \(1/2\) complex in this family. Nothing here assumes fully rounded SLPs.

With a **single** singular pair and cyclic J with a nonreal eigenvalue, the complete real diagram additionally has \(\gamma=1\) at \(D+1\), and exact bounded amplitude from \(D+2\) onward. A literal 0/1 example is \(L_k\oplus L_\ell^\top\oplus (xI+yP_3)\), where \(P_3\) is the permutation of a 3-cycle. Then \(D=k+\ell+4\). Over C the isolated-oracle accuracy exponents are \(1/2\) at D and 1 from \(D+1\); over R they are \(1/3,1/2,1\) at D, D+1, D+2 and beyond. This is a fixed-dimensional restriction of matrix multiplication, not a dense-MM exponent improvement.

## 1. Quantitative obstruction by separating split determinant forms

Use any fixed canonical basis, and combine the whole singular part into S and the regular part into R. The canonical total is \(\operatorname{diag}(S,R)\). For an arbitrary real rank-\(D\) approximant write its block pencil as
\[
  M'=\begin{pmatrix} S'&E\\ F&R'\end{pmatrix},
  \qquad E,F=O(\varepsilon),\quad R'=R+O(\varepsilon)
\]
in coefficient norm. Choose a fixed set of \(2D+1\) distinct finite real evaluation points \(x=z,y=1\), all away from the finite real roots of \(\det R\), so \(R'(z)^{-1}\) is uniformly bounded there for small bias. As in F345 normalize all product left and input factors. Some \(D+1\) of these points have \(|a_i z+b_i|\ge c>0\) simultaneously for every product i, because each left form excludes at most one by the two-value norm bound. The tape has exactly D nonzero terms and invertible factor matrices U,V (conciseness). By F345 §1, at every such good point
\[
     \|M'(z)^{-1}\|\le C\Gamma .
\]
This bound concerns the whole physical inverse, not the hypothetical inverse of the singular target.

At a good point the Schur complement \(S_e=S'-E(R')^{-1}F\) is invertible, and \(S_e^{-1}\) is the singular-position block of \(M'^{-1}\). Thus
\[
 \det S'\det R'=\det M'\det\big(I+S_e^{-1}E(R')^{-1}F\big).
\]
If \(\Gamma\varepsilon^2\) is small (otherwise the claimed lower is already true), the last factor is \(1+O(\Gamma\varepsilon^2)\). The key is that removing both cross blocks changes this determinant only through their **product**, not by \(O(\varepsilon\Gamma)\) as a direct full-matrix perturbation would suggest. This is a relative estimate for each good point, valid even when \(\det M'\) is tiny.

Use the \(D+1\) points to interpolate the homogeneous determinant of degree D after setting y=1. The interpolation norms are uniformly bounded over all finite subsets of the prescribed points, so with D-polynomial coefficient Euclidean norm
\[
 \|\det M'-(\det S')(\det R')\|
       \le C\Gamma\varepsilon^2\,\|\det M'\|.
\]
The right is controlled relative to the **whole coefficient vector**, not relative to a possibly zero target determinant. The nonzero polynomial \(\det M'\) is a real split binary form (possibly with real infinity roots), being \((\det U)(\det V)\prod_i \ell_i(x,y)\). Normalized real split forms of degree D are compact: take the image of the product of D unit circles of real linear factors and normalize the nonzero product. They are disjoint from the unit-norm subspace of multiples of fixed \(\det R\), which has a nonreal zero. The same separation holds uniformly for multiples of \(\det R'\) when \(R'\to R\): multiplication by a fixed nonzero form is injective on the fixed coefficient space, so its least singular value stays positive; any convergent unit-norm sequence of multiples of \(\det R'\) then limits to a multiple of \(\det R\). Consequently the relative error above is bounded below by a positive constant, proving \(\Gamma\varepsilon^2\gtrsim1\). This argument does not count roots of small numerical determinants or require simple spectra; it also works for arbitrary tiny coefficients in the tape.

## 2. Two bridges absorb one cyclic regular block with exactly D products

Consider one \(L_k,L_\ell^\top\) pair with a real cyclic regular block \(Q(x,y)=xI+yJ\) of size d. At t=1 build the fixed pencil ordered as right, regular, left:
\[
M_*=\begin{pmatrix}L_k&0&0\\ R_1&Q&0\\ C&S_1&L_\ell^\top\end{pmatrix}.
\]
For \(f_{k,j}=(-y)^{k-j}x^j\), the determinant, up to fixed sign, is
\[
 (\det Q) f_\ell^\top C f_k
             - f_\ell^\top S_1\,\operatorname{adj}(Q)\,R_1 f_k .
\]
This holds by Schur on generic evaluations and the single-pair expansion F344, hence polynomially everywhere. Let \(R_1=y\,u\,e_0^\top\), \(S_1=y\,e_0 v^\top\) with u real cyclic for J. The second summand is, up to a nonzero sign, \(y^{k+\ell+2}v^\top\operatorname{adj}(Q)u\). In the y=1 chart, the map \(v^\top\mapsto v^\top \operatorname{adj}(zI+J)u\) is a linear isomorphism onto polynomials of degree <d: vanishing implies \(v^\top(zI+J)^{-1}u=0\) there, and Laurent expansion at infinity gives \(v^\top J^j u=0\) for all j, so \(v=0\) by cyclicity. Pick the desired monic split determinant \(P(x,y)=\prod_{i=1}^{D}(x+\alpha_i y)\) with distinct finite real \(\alpha_i\). Divide \(P(z,1)\) by monic \(\det(zI+J)\); the quotient has degree \(k+\ell+1\) and its homogeneous version is obtained by the free C bridge of F344. The remainder has degree <d and is supplied by v, after adjusting the two fixed signs. The thus-realized \(M_*\) has invertible x slice and simple real normalized spectrum, hence exact D products.

Scale physical row groups by \(1,t,t^2\) and column groups by \(1,t^{-1},t^{-2}\), respectively. This leaves the target diagonal blocks exact, changes \(R_1,S_1\) to \(tR_1,tS_1\) and C to \(t^2C\). Hence bias \(O(t)\) and amplitude \(O(t^{-2})\) at D products. The bridges come from a fixed pencil with split spectrum before scaling; no huge data perturbation is hidden. Rational input in this canonical family permits choosing cyclic vectors and split nodes rational, making the entire tape rational. Pair disjoint groups when b>1; any remaining singular pairs use the cheaper F344 tape, and all products sum to the physical dimension.

## 3. Subsequent counts in the one-pair cyclic case

Here \(A=D+1\) in F345. At that count a nonreal eigenvalue of the regular block gives \(\Gamma=\Omega(\varepsilon^{-1})\) by its one-point real singular-value argument: real \(\ell(\lambda)\) bounded away from zero and extra rank drop at \(\lambda\). For the upper combine F344's O(\(\varepsilon^{-1}\)) approximate singular pair with an exact real cyclic regular tape using one rank-one feedback correction, as in F341. Compute the singular pair itself exact with one more term for the last phase. This gives independent quantitative witnesses for all claims in the illustrative complete real diagram. For many noncyclic groups beyond the available b bridge pairs, §1 still applies while a sharp rate need not be 2; no matching theorem is claimed there.

Prior: regular cyclic pole placement and exact-rank Kronecker accounting from [JáJá](https://epubs.siam.org/doi/10.1137/0208037), [Sumi–Miyazaki–Sakata](https://arxiv.org/pdf/0808.1167); classical compactness of real-rooted binary forms. The determinant *ratio* estimate via good evaluations applies to arbitrary approximants, not only the two-bridge ansatz. Replay `python3 f346-replay/verify_real_mixed_bridges.py` checks the coupled real rational pencil coefficients, assigned determinant, exact inverse-Schur ratios at many evaluations, amplitude at multiple scales, including an independently verified literal cycle. No publication.
