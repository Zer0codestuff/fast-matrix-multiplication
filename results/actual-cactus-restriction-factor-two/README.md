# A sharp factor-two law for actual cactus rank under tensor restriction

For every three-way tensor \(T\) over any field and every arbitrary linear restriction \(S\) of \(T\),
\[
                     cR(S)\le 2cR(T).
\tag{1}
\]
Cactus ranks here are **actual** geometric Segre scheme lengths, not the ranks of the closures of their loci. The constant two is sharp over every field: explicit ordinary matrix-product tensors are exact coordinate restrictions of powers of big Coppersmith–Winograd tensors with ratios tending to two. At finite \(q=11\), the construction restricts a source of actual cactus rank \(28{,}561\) to a target of actual cactus rank at least \(29{,}403\). More generally for \(m\ge3\) factors, every restriction satisfies \(cR(S)\le(m-1)cR(T)\); sharpness is asserted only for \(m=3\). No ordinary square scalar count or exponent is changed.

## 1. Realize the restricted form by a regular algebra of length \((m-1)r\)

Work over an algebraic closure. Suppose \(T\) is actually spanned by a finite Segre scheme of length \(r\). Choose a projective chart on each factor avoiding all support points. With \(A\) the length-\(r\) coordinate algebra, all normalized linear-coordinate tables are maps to \(A\), and their product is evaluated by a linear functional \(\lambda:A\to F\) giving \(T\). Composing with arbitrary linear maps on the input spaces produces the restricted form
\[
                           \lambda(x_1\cdots x_m).
\tag{2}
\]
Here \(x_i\) is the original \(A\)-valued linear table of the restricted input; its image may contain no unit at all. Quotient \(A\) by the radical of the multiplication pairing \(\lambda(ab)\), which is an ideal, so the pairing is nondegenerate. This can only decrease length and does not change (2). Zero tensors are immediate.

Fix any residue character \(\rho:A\to F\). By the perfect pairing there is \(s\in A\) with \(\lambda(sa)=\rho(a)\) for all \(a\). It follows that \(\lambda(s)=1\) and \(as=\rho(a)s\), by testing the latter against the perfect pairing. This does not require \(A\) to be local.

For each input space choose a scalar linear form \(f_i\ne0\) and a nonzero scalar \(\kappa_i\) such that
\[
 \rho(x_i+f_i1)=\kappa_i f_i,\qquad
 x_i+f_i1\text{ has some unit in its image}.
\tag{3}
\]
If \(\rho\circ x_i\ne0\), take \(f_i\) to be a nonzero multiple of that form, avoiding the finitely many multiples for which any residue of \(x_i+f_i1\) would vanish identically. Then its selected residue is a nonzero multiple \(\kappa_i f_i\). If \(\rho\circ x_i=0\), take a nonzero \(f_i\) avoiding the finitely many negatives of the other residue forms, and use \(\kappa_i=1\). Because no residue form now vanishes identically, an input can be picked outside their finitely many kernels. These choices use only that the algebraic closure is infinite, including in characteristic two.

Take \(B=A[z]/(z^{m-1})\) and the functional
\[
 \Lambda\Bigl(\sum_{j=0}^{m-2}b_j z^j\Bigr)=\sum_{j=0}^{m-2}\lambda(b_j).
\]
Start the new tables at \(b_i=x_i+(1-z)f_i\). Expanding their product, a term in which a subset of \(u\) factors supplies \(f_i\) has coefficient from evaluating the truncation of \((1-z)^u\) at \(z=1\). This equals \(1\) for \(u=0\), zero for \(1\le u\le m-2\), \(\eta=(-1)^m\) for \(u=m-1\), and \((m-1)\eta\) for \(u=m\). Thus the only terms beyond (2) are
\[
 \eta\sum_i \lambda(x_i)\prod_{j\ne i} f_j
             +(m-1)\eta\,\lambda(1)\prod_i f_i.
\tag{4}
\]
Put \(g_i=-\eta\lambda(x_i)\), adding \(-(m-1)\eta\lambda(1) f_1\) to \(g_1\). Replace each \(b_i\) by the **linear** table
\[
                 \widetilde b_i=b_i+z^{m-2}s\,g_i/\prod_{j\ne i}\kappa_j .
\tag{5}
\]
Two corrections multiply to zero since \(2(m-2)\ge m-1\). In a single correction all other tables evaluate at \(z=0\), and \(s\) evaluates their selected residue by (3). Its contribution to \(\Lambda\) is exactly \(g_i\prod_{j\ne i} f_j\). Thus (5) removes (4) exactly. It also retains the unit condition (3), because the modified terms are nilpotent corrections.

To read these tables as an actual Segre scheme, in each choose a unit value, divide the entire table by that unit, and weight \(\Lambda\) by the product of all the chosen units. The ratios include a unit coordinate in each affine factor. The subalgebra they generate is a quotient of the coordinate algebra of that affine chart, and its spectrum is a closed finite scheme in the product (closed also in the projective product because finite schemes are proper). Its degree is at most \(\dim B\le(m-1)r\), and the new functional gives exactly (2). This proves the upper, with \(B\) just a dual-number extension for \(m=3\). The variable \(z\) is nilpotent, **not** a degeneration parameter. No smoothability assertion is made about \(B\).

## 2. Sharp coordinate family from ordinary outer products

Use the fourth power of big \(C_q\). As a trilinear Frobenius form the big tensor is multiplication in the local algebra with one unit, \(q\) ordinary degree-one coordinates, and one top coordinate, with ordinary-coordinate pairing the identity. Its fourth product is the form on the product algebra of dimension \(r=(q+2)^4\). The unit slice is perfect, so its flattening lower bound is \(r\), and its own affine coordinate scheme gives actual cactus upper \(r\).

Project away the top symbol in each digit. With the digits numbered \(0,1,2,3\), select \(S_0=\{0,1\},S_1=\{0,2\},S_2=\{0,3\}\). In physical mode \(j\) retain words active in all four digits (the long bank), words active exactly at \(S_{j-1}\) (plus), and words active exactly at \(S_{j+1}^c\) (minus); inactive digits have the unit symbol. Subscripts are modulo three. Little CW matches two ordinary coordinates and one unit in every surviving digit. In total eight active symbols are required, so exactly one leg is long and both others short. For long mode \(i\), the only complementary pair at the other two legs is the plus bank \(S_i\) at \(i+1\) and minus bank \(S_i^c\) at \(i-1\). Their fine-coordinate match is exactly the complete ordinary outer product with size \(N=q^2\) on each short axis. Thus the restriction is \(H_{N,1}\), the sum of three independent such outer products with long modes rotated. All coordinate maps and coefficients of the identity are integral.

Each factor of this target has dimension \(D=N^2+2N\); its largest slice rank is at most \(3N\) (the three independent summands each have slice rank at most \(N\)). A genuine Segre scheme of length \(h\) for it admits a Frobenius quotient of its chart coordinate algebra as in §1, and the retained table maps remain injective by target concision. A chart unit in the reference table gives a perfect slice before restriction to the other two \(D\)-dimensional banks. That restricted slice has rank at least \(2D-h\). Hence \(cR(H_{N,1})\ge2N^2+N=2q^4+q^2\). Together with (1),
\[
 \frac{2q^4+q^2}{(q+2)^4}
 \ \le\ \frac{cR(H_{q^2,1})}{cR(C_q^{\boxtimes4})}\ \le\ 2 .
\]
The ratio tends to two. This also proves the stated finite increase at \(q=11\). The coordinate restriction kills the unit support of the source projective scheme, so regular projection of that original scheme would not be a valid shortcut.

## 3. Prior art, scope and verification

[Jagiełła–Jelisiejew 2026, Theorem 1.3 and Corollary 4.11](https://arxiv.org/html/2604.24879v1) give the chart/Frobenius characterization with **regular** restriction. The distinction from arbitrary restriction at base points also appears in [Ganz, December 2026, §13.1](https://hexagonmath.org/pdf/2612.02657v1#page=56), proving **border** cactus monotonicity by a closure argument. The December prior-art gate also checked [Bernardi–Jelisiejew–Reig Fité](https://arxiv.org/abs/2606.30600), [Ballico–Bernardi–Gesmundo](https://arxiv.org/abs/1707.06389), [Christandl–Gesmundo–Jensen](https://arxiv.org/abs/1801.04852), [Solomonik–Bläser 2026](https://arxiv.org/abs/2610.26563), and the available GitHub literature indexes. No matching universal sharp factor-two law was found. The claim is about actual three-way Segre scheme lengths, not partially symmetric rank under a change of embedding, not geometric border-rank blow-up, and not an arithmetic rank bound.

Exact local replay with pipefail: shasum -a 256 -c SHA256SUMS and python3 -B verify.py | cmp - verified.json. The code verifies the regularization coefficient-by-coefficient for orders three through seven, including characteristic two and multiple support points; it also exhaustively checks the sparse ordered fourth-power coordinate restriction and finite rank inequality.
