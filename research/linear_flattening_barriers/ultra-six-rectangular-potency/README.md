# A universal linear-flattening barrier in arbitrary rectangular formats

Over \(\mathbb C\), let \(\Pi(a,b,c)\) be the supremum of
\(\max_T\operatorname{rank}L(T)/\max_{x,y,z}\operatorname{rank}L(x\otimes y\otimes z)\)
over nonzero linear matrix-valued maps on \(a\times b\times c\) tensors. For \(a\le b\le c\),
\[
 \boxed{\quad \Pi(a,b,c)\ \le\ \min\{ab,\ 2abc/(ab+c)\}. \quad}
\]
This is a universal bound on **every linear flattening**, not merely Koszul flattenings or a special family of tensors. For odd \(a=2e-1\) and sufficiently large \(n\), the bound is sharp:
\[
 \Pi(a,n,n)=\frac{2an}{a+1}.
\]
In particular \(\Pi(3,n,n)=3n/2\) for \(n\ge3\), and \(\Pi(5,n,n)=5n/3\) for every \(n\ge5\). For even \(a\) the bound is an upper bound, not an equality claim. A normalized rank bound of potency \(v\) can certify at most \(\lceil v\rceil\) when expressed in integer border rank. This is not a new scalar product count for ordinary matrix multiplication.

The normalization and fourth-moment setup are from [Lovitz, *Explicit tensors beyond the linear flattening barrier*, Lemmas 4.1–4.2](https://arxiv.org/pdf/2610.08504#page=11). The new step here is solving the unequal-dimension moment inequalities rather than replacing all dimensions by the largest. It recovers the cubic bound \(2n^2/(n+1)\), and a different cap when the smallest dimension is fixed.

## 1. Balanced coefficient matrices

For a fixed \(L\) put \(r=\max_T\operatorname{rank}L(T)\) and \(\rho=\max_{\text{simple }T}\operatorname{rank}L(T)\). Compress to an invertible \(r\)-by-\(r\) minor at some witness \(T_*\). As in Lovitz's Lemma 4.1, the coefficient matrices can be balanced to
\[
 \sum M_{ijk}M_{ijk}^\dagger=\sum M_{ijk}^\dagger M_{ijk}=I_r
\]
while retaining rank at most \(\rho\) on simple tensors. For completeness, on the compact set of coefficient tuples satisfying the simple-rank constraint and total squared Frobenius norm at most \(r\), maximize the absolute determinant at \(T_*\). The maximum is positive. Left multiplication by the inverse square root of the positive first marginal preserves admissibility and multiplies that determinant by the inverse square root of the marginal determinant. The arithmetic–geometric mean inequality forces the marginal to be the identity at the maximizer. The right-hand argument is identical. This normalization works for unequal coefficient-index lengths without modification.

## 2. Three unequal-dimension inequalities

Let \(D=abc\), write \(V\) for the five-factor tensor of these coefficients with matrix factors \(P,Q\) and input factors \(A,B,C\), and put \(w=V\otimes\bar V\). On the two copies of a factor \(E\), \(J_E=|\Omega_E\rangle\langle\Omega_E|\), where \(\Omega_E=\sum_i e_i\otimes e_i\). Products \(J_S\) commute over subsets of factors. Use \(\langle K\rangle=w^\dagger Kw\). For any subset of the five factors, \(\langle J_S\rangle=\langle J_{S^c}\rangle\): both are the fourth Schatten moment of the same matrix unfolding. Set \(\eta=\langle J_P+J_Q\rangle=2r\) and
\[
 x=\langle(J_P+J_Q)J_A\rangle/\eta,\quad
 y=\langle(J_P+J_Q)J_B\rangle/\eta,\quad
 z=\langle(J_P+J_Q)J_C\rangle/\eta.
\]
Complement symmetry exchanges \(x\) with the normalized \(BC\)-pair, \(y\) with \(AC\), \(z\) with \(AB\). The empty and full input subsets both have normalized expectation one.

Every \(d_EI-J_E\) is positive semidefinite. Taking expectations against \(J_P+J_Q\) of the product of all three such complements, then taking the two products with the \(A\)- or \(B\)-complement replaced by its \(J\), gives:
\[
 \begin{split}
 (bc-a)x+(ac-b)y+(ab-c)z&\le abc-1, \tag{1}\\
 bc\,x &\ge b\,y+c\,z-1, \tag{2}\\
 ac\,y &\ge a\,x+c\,z-1. \tag{3}
 \end{split}
\]
These are expectations of specific positive operators, so no independence of the three swap variables is assumed.

If \(a=b=c=1\) the claim is immediate. Otherwise \(bc-a>0\). Substitute (2) in (1), and in (3), respectively:
\[
 (c-1/c)y+(b-1/b)z\le bc-1/(bc),\qquad
 a(c-1/c)y\ge(c+a/b)z-1-a/(bc).
\]
Together they give \(z\le(abc+1)/(ab+c)\). By (1),
\[
 x+y+z\le \frac{abc-1+(b-a)(c+1)y+(c-a)(b+1)z}{bc-a}.
\]
Replace \(y\) by its upper bound from the first simplified inequality. The coefficient of \(z\) in the result is nonnegative, because
\[
 \frac{(b-1)c}{b(c-1)}\le1,\qquad c-a\ge b-a\ge0.
\]
Hence the upper endpoint for \(z\) gives the best bound in these inequalities. At that endpoint take \(y=(bc+a)/(ab+c)\) and \(x=(ac+b)/(ab+c)\); these are the equality values of (1)–(3). Therefore
\[
 1+x+y+z \le \frac{(a+1)(b+1)(c+1)}{ab+c}. \tag{4}
\]
The case \(c=1\) was already excluded; the proof permits \(a=1\) or \(b=1\). These inequalities do not require \(ab-c\ge0\), so they also hold before applying the elementary \(ab\) cap in very wide formats.

## 3. Potency and sharp witnesses

Evaluate \(M=\sum x_i' y_j' z_k'M_{ijk}\) at independent uniform unit complex vectors in the three input spaces. The sphere second moment gives \(\mathbb E\|M\|_F^2=r/D\). The fourth moment, with the complex sphere coefficients \(I+J_E\) divided by \(d_E(d_E+1)\), gives
\[
 \mathbb E\|M\|_{S_4}^4 =
 \frac{\eta(1+x+y+z)}{D(a+1)(b+1)(c+1)}
 \le \frac{2r}{D(ab+c)}.
\]
This is the same contraction identity as Lovitz's Equation (4.5), retaining the three different sphere denominators. Cauchy–Schwarz on the at-most-\(\rho\) nonzero squared singular values and then on the expectation gives
\((r/D)^2\le\rho\,\mathbb E\|M\|_{S_4}^4\), proving \(r/\rho\le 2D/(ab+c)\). The elementary cap \(ab\) follows by decomposing every tensor into at most \(ab\) simple terms along standard bases of the first two factors. At \(c\ge ab\), the flattening separating the first two factors from the third attains \(ab\).

For \(a=2e-1\), wedge degree \(e-1\) along the first factor has square size \(n\binom{a}{e-1}\), with pure-term rank \(\binom{a-1}{e-1}\). If invertible on a witness its potency is exactly \(2an/(a+1)\). [Lovitz Lemma 3.1](https://arxiv.org/pdf/2610.08504#page=7) provides a size-\(e\) witness, and [Theorem 5.2](https://arxiv.org/pdf/2610.08504#page=15) one of size \(a\). These direct-sum on the two large factors while sharing the first factor; the corresponding Koszul matrix is block diagonal. Since \(\gcd(a,e)=1\), every \(n\ge(e-1)(a-1)\) admits such a sum. For \(a=3\) this suffices. For \(a=5\), an exact modular witness of size \(4\) is included in the replay; together with size \(3\) and Lovitz's size \(5\), this covers all \(n\ge5\). This proves sharpness for the stated odd thin shapes, not for unequal large dimensions.

## Scope against preceding work

This universal ceiling is separate from the [pointwise ceiling of \(N\)](../ultra-six-five-cactus/README.md) for a special five-slice family. The latter family has a border/pointwise linear gap, but its certified border lower bound does not exceed this universal \(5N/3\) ceiling. The new universal result does not itself produce explicit tensors of border rank exceeding \(5N/3\). A generic five-slice tensor does exceed it for large \(N\) by the dimension of secant varieties. Turning that fact into a comparably short deterministic binary construction remains separate.

## Two consequences and the scope of the moment bound

1. **Sharp dependence on the number of generators of a matrix space.** Let \(\mathcal S\ne0\) be a complex \(a\)-dimensional matrix space, and let \(\rho\) be its maximum ordinary rank. On an \(a\times n\times n\) input, map the slices \(T_i\) to \(\sum_i A_i\otimes T_i\), for a basis \(A_i\) of \(\mathcal S\). The maximum pure-input rank is \(\rho\). The maximum unrestricted rank is the rank of the size-\(n\) blow-up of \(\mathcal S\). Divide the rectangular bound by \(n\), then take the blow-up limit using [Derksen and Makam, Lemma 1.8](https://arxiv.org/pdf/1606.06701#page=3). It gives \({\rm ncrk}(\mathcal S)/\rho\le 2a/(a+1)\). Their exterior-multiplication spaces (Theorem 1.15 of the same paper) attain this for every odd \(a\). This is a dimension-sensitive form of the strict factor-two bound. The factor \(2a/(a+1)\) upper bound is the inference here; the attaining examples are theirs.
2. **Four-slice generic gap.** The \(q\)-th secant cone of \(4\times n\times n\) has dimension at most \(q(2n+2)\). With \(q=2n-2\), this is \(4n^2-4\), so generic border rank is at least \(2n-1\). For \(n\ge4\), every linear flattening in this format certifies at most \(\lceil8n/5\rceil\). This gap grows linearly. It is a generic statement and does not give a four-slice cactus-rank-\(n\) separating family.

For ordinary multiplication of shape \((m,n,p)\) with \(m\le n\le p\), the three tensor factor dimensions are \(mn,mp,np\). The rectangular theorem gives the pure linear-rank-method ceiling \(\lceil 2m^2np/(m^2+1)\rceil\); for \(m=2\) it is \(\lceil8np/5\rceil\). This substitution gives no lower bound on that particular tensor, and does not limit techniques that first perform nonlinear border substitution.

The endpoint in (4) is attained at the level of abstract joint-atom probabilities of \(J_A/a,J_B/b,J_C/c\), for every sorted format. At the endpoint the empty atom and the singleton \(A,B\) atoms vanish. After putting all probabilities over denominator \(abc\), the numerator for the singleton \(C\) atom is \(abz-ax-by+1=c(a^2-1)(b^2-1)/(ab+c)\). The numerators for the two-success atoms are \(ax-1,by-1,cz-1\), in complement order, and all are nonnegative; the all-success atom has numerator one. This shows that abstract positivity and complement symmetry alone cannot improve (4). It does not assert attainability by actual coefficient tensors in every rectangular format.

See [HIGHER-ORDER.md](HIGHER-ORDER.md) for a separate equal-side argument in arbitrary order up to a quadratic threshold in the side length.

## Exact replay

    python3 -B verify.py | cmp - results.json
    python3 -B verify_higher.py | cmp - higher-results.json
    shasum -a 256 -c SHA256SUMS

The first replay checks 3,276 rectangular endpoint shapes, five fourth-moment examples and nine full modular Koszul ranks, including the additional size-four seed for the five-slice result. The second uses rational arithmetic throughout.
