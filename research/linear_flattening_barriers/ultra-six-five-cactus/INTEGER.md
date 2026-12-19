# Integer realizations of the five-slice separation

The [main theorem](README.md) admits a deterministic, specified integer family with polynomial-size integer arithmetic circuits. It also gives a randomized generator with polynomial expanded binary length and polynomial running time. These two forms of explicitness should not be conflated. The deterministic entries can have enormous binary length; the randomized generator does not certify individual outputs.

## Parametrization and an equation that must exist

Fix \(a\ge520,\ N=4a+30,\ q=N+\lceil(a^2-248a-991)/(8a+63)\rceil-1\). Use the main note's rational chart for the four-operator modules. Its Cramer pivot choices are determined by taking the lexicographically first maximal independent columns of the three linear systems at the given rational witness. Add the independent isotropic graph parameters and the four symmetric \(P_i\). Append the fixed \(A_0,A_0^\vee\) operators, conjugate by a freely variable \(G\in\mathrm{GL}_N\), then form a tensor with an independently variable invertible first slice \(J\) and remaining slices \(JGM_iG^{-1}\). Clear all denominators by multiplying the entire tensor by a common scalar polynomial. The resulting integer polynomial map is denoted by \(\Psi\). The free first slice absorbs this scaling on the chart. The open restrictions consist of nonvanishing denominators and invertibility of \(G,J\); their product is a nonzero polynomial \(P_{\mathrm{open}}\).

The closure of the image has dimension at least
\[
 D_*=N^2+17a^2+4a-1.
\]
Write \(p=q(2N+3)<D_*\), and take \(d_0=1+\max\{p,D_*!\,4^p\}\). Choose any \(D_*\) algebraically independent ambient coordinate functions on the image closure. Their monomials of degree at most \(d_0\) number at least \(d_0^{D_*}/D_*!\). On a sum of \(q\) simple tensors normalize the first coordinate in each of the two large factors to one, a dense affine parametrization in \(p\) variables. Each tensor coordinate becomes a sum of \(q\) monomials of degree at most three. The dimension of possible substituted polynomials of degree at most \(3d_0\) is at most \(S=(4d_0)^p<d_0^{D_*}/D_*!\). The coefficient matrix of this substitution has integer entries of modulus at most \(q^{d_0}\).

There is therefore a nonzero polynomial \(f\) vanishing on all border-rank-\(q\) tensors but not on the image closure, by algebraic independence. A maximal-minor dependence gives an integer \(f\) with at most \(S+1\) nonzero monomials and coefficients at most \(S!q^{d_0S}\) in modulus. The generator below does not need to find \(f\); it uses only these uniform degree and height bounds.

## Specified specialization

Let \(L\ge1\) bound the degrees of the coordinates of \(\Psi\) and of \(P_{\mathrm{open}}\), and \(K\ge1\) bound their sums of absolute coefficients. These integer upper bounds can be obtained from their fixed construction formulas by addition and multiplication bounds and the determinant majorant \(h!K_0^h\) for \(h\)-by-\(h\) polynomial entries of coefficient sum at most \(K_0\). Denominators in each linear system are first cleared. There are a constant number of nested determinant layers: three successive Cramer systems of size \(O(a^2)\), the polynomial graph isometry, and \(\det G,\operatorname{adj}G\). Thus \(L\) is polynomial in \(N\) and \(\log K\) is polynomial in \(N\). Use these formula-based upper bounds, not expansion of the symbolic determinants, to choose
\[
 B_0=2+d_0 L+L,\qquad
 \eta=S^2+S+d_0S(q+1)+d_0K+K+2,\qquad
 x_i=2^{\eta B_0^i},
\]
in any fixed row-major order of the \(O(N^2)\) chart parameters. The polynomials \(f\circ\Psi\) and \(P_{\mathrm{open}}\) are nonzero and of degree less than \(B_0\). Their coefficient sums are less than \(2^\eta\): for the first use \((S+1)S!q^{d_0S}K^{d_0}\), and for the second use \(K\). Under \(x_i=t^{B_0^i}\) each monomial gets a different exponent by positional expansion. Therefore the leading integer term dominates all lower terms at \(t=2^\eta\). The resulting specified integer tensor has \(f(\Psi(x))\ne0\) and is realized by the finite length-\(N\) scheme from the main theorem, with invertible first slice. Its border rank and cactus rank have the claimed separation. Computing exponent descriptions and forming the entries by repeated squaring and determinant circuits uses polynomial-size integer arithmetic circuits; expanding the integer entries generally does not use polynomial time.

For a polynomial-bit alternative, choose each parameter independently and uniformly from an integer interval of length a power of two exceeding \(4(d_0L+L)\). The nonzero polynomial \((f\circ\Psi)P_{\mathrm{open}}\) has degree at most \(d_0 L+L\); the polynomial grid bound gives success probability above \(3/4\). Parameter values have polynomial bit length because \(\log d_0=O(N^2\log N)\), and evaluating the rational chart and clearing its denominators costs polynomial time in bit operations. No bound here yields a proof that a particular small random sample is outside the secant locus.
