# Sharp border-versus-exact separation for width-three private tapes

**Exact statement in a projected model.** There are k independent
desired diagonals, each a width-three dot product. The price counts
ordinary one-left-form times one-right-form gates in a private tape.
All cross-position monomials may be corrected separately/freely;
diagonal monomials may not. In the **border** version allow Laurent
coefficients in a formal parameter \(t\), and require the **projected
diagonal polynomial** to be regular and specialize to the correct
one. Under this definition its border private gate count is exactly
\[
                               k+2
\]
over every coefficient field. In characteristic two its exact
private gate count is
\(k+\min\{d:\binom d2\ge k\}=k+\Theta(\sqrt{k})\),
from the [independently verified exact width-three tape](MULTILANE-PRIVATE-CHAR2-QUADRATIC-BOUND.md).
This is a separation for the same projected private tape, not a
full matrix multiplication rank or border-rank bound. A paid literal
cross bank may be used before specializing; its cost is additional.
The degeneration has growing degree and does not give the same
exact count by evaluation/interpolation.

## 1. Width three costs k+2 in the border private tape

Number positions \(1,\ldots,k\) and lanes \(1,2,3\).
Pay two shared ordered products
\[
 P_1=\left(\sum_j t^j A_{j1}\right)\left(\sum_j B_{j1}\right),
 \qquad
 P_2=\left(\sum_j t^{-j} A_{j2}\right)\left(\sum_j B_{j2}\right).
\]
The output at i uses \(t^{-i}P_1+t^iP_2+P_i^\star\), where
\(P_i^\star\) is one private ordered product with these local
left/right summands:
\[
  (A_{i3},B_{i3})\text{ at }i;\quad
  (-t^{j-i}A_{j1},B_{j1})\text{ at }j<i;\quad
  (-t^{i-j}A_{j2},B_{j2})\text{ at }j>i.
\]
At diagonal i all three lanes have coefficient 1. At j<i the
private gate cancels the sole negative valuation (lane 1), and
at j>i it cancels the sole negative valuation (lane 2). The only
diagonal error has coefficient \(t^{|i-j|}\) on the other lane,
hence vanishes at specialization. Coefficients and cancellations
are integral Laurent monomials, and each left factor precedes
its right factor. If needed, before specializing subtract the
full Laurent coefficient of each literal crossed monomial using
one already-paid bank value for that ordered physical/lane pair.
No inversion of a data-ring element is needed for this formal
identity.

## 2. Flat spans give a general width-w lower

Let \(\mathcal E=\bigoplus_i F I_w\) be the k-dimensional
desired output span inside \(\bigoplus_i \mathrm{Mat}_w\).
Over the Laurent field each projected gate is an array whose
every block is a dyad or zero. Let \(S(t)\) be their span, of
dimension q (so \(k\le q\le r\)). Its flat limit \(S_0\) has
dimension q and contains \(\mathcal E\): the approximate
outputs have regular coefficients with the stated limits.

Put \(s=q-k+1\ge1\). Choose any s linearly independent
projected gates and take the flat limit \(U_0\) of their span.
Then \(U_0\subseteq S_0\) and \(\dim U_0=s\), so
\(\dim U_0+\dim\mathcal E>q\) and there is a nonzero vector
in \(U_0\cap\mathcal E\). But every block of every vector in
that generic s-gate span has rank \(\le s\); polynomial minors
preserve this on every element of its specialized flat span.
Explicitly, intersect the Laurent subspace with the power-series
lattice (a saturated direct summand) and reduce a lattice basis
modulo t; every vector of the special fiber is the limit of such
a regular combination, without requiring the coefficients on
the original gates to be regular. Any nonzero vector of
\(\mathcal E\) has rank w on a block. Thus \(s\ge w\) and
\[
                               r\ge k+w-1 .
\]
This covers all fields and all widths. Width2 achieves \(k+1\)
already exactly by the usual one shared gate; width1 is k.
The optional secant argument below was the original proof for
width at least 3 and is not needed for this stronger lower.

### Optional alternate check for at least k+2

We prove the stronger lower \(k+2\) for any width \(w\ge3\).
A projected gate has vector of matrices \(D=(D_i)_i\) in
\(\bigoplus_i {\rm Mat}_w\), each \(D_i\) of rank at most one.
The desired diagonal output span is
\(\mathcal E=\bigoplus_i F I_w\).
After extension to a Laurent field if needed, take the span
\(S(t)\) of all projected gates. Its flat limit \(S_0\) has the
same dimension and contains \(\mathcal E\) because the
approximate target outputs are regular and have those limits.
One explicit justification: intersect \(S(t)\) with the power
series lattice, which is a saturated direct summand, and reduce
a lattice basis modulo t. Thus the limits of any regular
vectors in \(S(t)\), including individually valuation-normalized
vectors, are in \(S_0\).

If \(r\le k+1\), \(\dim S(t)\) is either k or k+1.
At least one nonzero projected gate has a normalized nonzero limit
R, componentwise rank ≤1 by closedness. Thus the possibility
\(S_0=\mathcal E\) is impossible: \(\mathcal E\) contains no
nonzero such array. So \(S_0=\mathcal E+\langle R\rangle\).
Every other nonzero gate ray also specializes to this same
projective ray R: if \(F_i=\alpha_i I_w+\beta R_i\) and
\(\alpha_i\ne0\), its rank is at least \(w-1\ge2\).

Since \(\dim S(t)=k+1\ge2\), pick **two linearly independent
projected gates**. Normalize their arrays \(X(t),Y(t)\) by the
same nonzero coordinate of R, obtaining its value 1 for both
and the same limit R at every coordinate. Their difference is
nonzero and has that coordinate 0. Scale it by the reciprocal
of its leading t-power to produce a nonzero limit Z, which
lies in \(S_0\) and is not proportional to R.
Write \(Z_i=\alpha_i I_w+\beta R_i\).

- If \(R_i=0\), then \(Z_i\) is a specialization of a scaled
  difference of two rank-one matrices, so rank ≤2. Thus
  \(\alpha_i=0\) (w≥3).
- If \(R_i\ne0\), let \(t^s\) be the valuation of the **whole**
  difference \(X-Y\). In the equation
  \(f(X_i)-f(Y_i)=0\) for any 2×2 minor, divide by \(t^s\) and
  specialize. Factoring the difference of products shows
  \(df_{R_i}(Z_i)=0\), including if this particular block
  vanishes at higher order. Thus \(Z_i\) is tangent to the
  rank-one variety at the nonzero \(R_i\). For \(R_i=uv^T\),
  that tangent space is
  \(\{u x^T+y v^T:x,y\in F^w\}\), by the minor equations with
  a nonzero pivot. It contains \(R_i\) and every member has
  rank ≤2. Hence \(Z_i-\beta R_i\) cannot be a nonzero scalar
  \(I_w\). Again \(\alpha_i=0\).

All \(\alpha_i\) vanish, contradicting Z nonzero with the selected
coordinate zero. This argument uses a secant difference rather
than assuming gate factor convergence or independence of their
leading directions. No characteristic restriction. For width 2,
one shared gate suffices exactly and k is impossible already by
the first limiting-span argument; width 1 is k.

## 3. Backend distinction and prior context

With a literal offdiagonal bank, the exact same subtraction of all
crossing terms is valid over \(F((t))\), since they are ordinary
ordered monomials with known Laurent coefficients. For a graph
that already has a verified matching partition and small literal
bank, one may therefore price each width-three matching of size k
at k+2 in a **global border** algorithm. This does not make
the bank free, and exact algorithms must still pay their own
private overhead. The usual degeneration/interpolation distinction
goes back to Bini and coauthors; this result identifies the exact
leading correction for one particular projected architecture, not
a new general rank descent. The analytic proof does not depend on
finding these factors by search. No publication.


Finite replay in `replay_multilane_private_border_width3.py`:
nine sizes up to k=64 exhaust all Laurent diagonal coefficients
and crossed-bank addresses. The algebraic lower's tangent step
has additionally 720 controls (717 nonzero leading secants)
over F2/F3/F7, widths 3–5, including cancellations through
order four. Finite checks do not replace the flat-limit argument.
