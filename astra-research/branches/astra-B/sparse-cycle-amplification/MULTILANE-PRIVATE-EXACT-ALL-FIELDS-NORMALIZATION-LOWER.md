# Exact private width-three overhead diverges over every field

**Theorem (fresh independent audit requested).** In the same projected
private matching model as
[the optimal border tape](MULTILANE-PRIVATE-BORDER-ALL-WIDTHS-OPTIMUM.md),
let k desired diagonals have contracted width \(w\ge3\), and let
\(r=k+d\) gates compute them **exactly**, allowing independently
billed corrections only on crossed physical positions. Then over
**every field**, including characteristic zero,
\[
                         k+d\le 4^{d-1}.
\]
In each fixed positive characteristic p there is the additional bound
\[
                         k+d\le \binom{d+p-1}{p}.
\]
At width three the border private count is exactly k+2, so the gap
between exact and border is unbounded even in characteristic zero.
The lower bound is logarithmic there, and is \(\Omega_p(k^{1/p})\)
in positive characteristic. No claim these are sharp for p≠2,
no unrestricted matrix rank, no limitation on exact arbitrary
data computations outside this projected model.

## 1. Degree two on the scalar-quotiented dyad space

Extend scalars to the algebraic closure, permissible for exact lower
bounds. Let \(W:F^r\twoheadrightarrow F^k\) route the private
gates, \(K=\ker W\) with dimension d. At physical position i,
the projection of gate j to its own \(w\times w\) diagonal input
pair is a matrix \(D_{ij}\) of rank at most one. Choose a lift
\(\alpha_i\in F^r\) of the standard output basis. If the column
features \(x_j\in F^d\) are the coordinate entries of a basis of K,
then for some matrix \(M_i\) of linear forms
\[
                 D_{ij}= \alpha_{ij} I_w+M_i(x_j).
\]
This follows coefficientwise by subtracting the required identity
and observing zero routing of every remaining entry. Set
\(\beta_{ij}=(D_{ij})_{11}\). The row \(\beta_i-\alpha_i\)
is an evaluation of a feature linear, so the k rows \(\beta_i\)
and the d feature-coordinate rows are linearly independent. If
\(x_j=0\), then \(D_{ij}\) is scalar and rank at most one,
so \(\beta_{ij}=0\) for all i; discard these zero columns.

For a rank-one matrix \(R\), write \(e_a=R_{aa}\).
Its **scalar-quotiented coordinates** are off-diagonal entries
and diagonal differences. Using distinct indices \(1,b,c\)
within its first 3 rows/columns,
\[
 e_1^2=(e_b-e_1)(e_c-e_1)-R_{bc}R_{cb}
                    +R_{1b}R_{b1}+R_{1c}R_{c1}.
\]
Here \(R_{ab}R_{ba}=e_a e_b\), including rank zero. Moreover
\(e_1\) times each scalar-quotiented linear coordinate is also a
homogeneous quadratic in such coordinates:
- for diagonal differences use \(e_1^2\) above and
  \(e_1 e_b=R_{1b}R_{b1}\) when \(b\ne1\);
- \(e_1R_{ab}=R_{a1}R_{1b}\) when \(a,b\ne1\);
- when \(1\in\{a,b\}\), choose \(c\notin\{a,b\}\) and use
  \(e_1R_{ab}=(e_1-e_c)R_{ab}+R_{ac}R_{cb}\).

All scalar-quotiented coordinates of \(D_{ij}\) come from
\(M_i(x_j)\), hence are linear in the features. For each i choose
a **single** linear \(\ell_i\) in their span that is nonzero
at every feature \(x_j\) with some nonzero scalar-quotiented
coordinate of \(D_{ij}\); a generic choice avoids a finite set
of proper hyperplanes. At a feature where \(\ell_i=0\), the
projection is zero by this choice, so \(D_{ij}\) is scalar of
rank≤1 and \(\beta_{ij}=0\). There are quadratics \(Q_i,P_i\)
with
\[
             \beta_{ij}^2=Q_i(x_j),\qquad
             \beta_{ij}\ell_i(x_j)=P_i(x_j).
\]

## 2. Bound the feature variety's degree, then its normalized O(1) sections

Let \(X\subset\mathbb P^{d-1}\) be the reduced projective variety
cut out by the quartics \(P_i^2-Q_i\ell_i^2\). It contains
the projective feature points. Take every irreducible component
\(Y\) and its finite birational normalization
\(\nu:\widetilde Y\to Y\). Where \(\ell_i\not\equiv0\) on Y,
\(P_i/\ell_i\) is a rational section of \(\nu^*\mathcal O_Y(1)\).
It is a regular section globally: in each trivialization its
square is the regular function represented by \(Q_i\), and an
integral rational function on a normal local domain is regular.
If \(\ell_i\equiv0\) on Y, set the section identically zero
there. On a given feature point \(x_j\) all choices of lifted
point on Y give the same evaluations, in the chosen projective
trivialization:
- if \(\ell_i(x_j)\ne0\), invert it and recover \(\beta_{ij}\)
  in homogeneous feature scale;
- if \(\ell_i(x_j)=0\), then \(\beta_{ij}=0\) by §1, and
  \(Q_i(x_j)=0\), so any extending root must be zero.

More explicitly pick a linear form h nonzero at every feature,
choose one normalized preimage of each on any component through
it, and divide section evaluations by the value of h (global
sections of the same line bundle). The evaluation space of the
**direct sum** of all normalized complete linear systems now
contains all vectors \((\beta_{ij}/h(x_j))_j\) and
\((x_{j,a}/h(x_j))_j\). Independence is unaffected by this
nonzero column scaling. Thus
\[
   k+d\le \sum_{Y\,\mathrm{component}\,of\,X}
                   h^0(\widetilde Y,\nu^*\mathcal O_Y(1)).
\]

For each component, the complete globally generated linear
system maps \(\widetilde Y\) to a nondegenerate image: there is
no linear relation among a basis of its sections. The image
projects rationally by the original linear sections to
\(Y\subset\mathbb P^{d-1}\); since their composite is the
birational \(\nu\), the complete-system morphism is itself
birational onto its image. The degree of that image is
\(\deg Y\), by the intersection number of the same pullback
hyperplane bundle and generic degree one. The standard
degree≥codimension+1 inequality for a nondegenerate projective
variety gives
\[
      h^0(\widetilde Y,\nu^*\mathcal O_Y(1))
          \le \deg Y+\dim Y
          \le (\deg Y)\,4^{\dim Y}.
\]
For dimension zero this just says one reduced point gives one
section.

A weighted Bézout cutting tree bounds the sum of the last
quantities by \(4^{d-1}\). Start with \(\mathbb P^{d-1}\)
of weight \(4^{d-1}\). Keep components wholly contained in X
as terminals; on every other positive-dimensional component
cut with a generic linear combination of the defining
quartics not vanishing identically on any of them (finitely
many exclusions). The degrees of each parent's children
sum to ≤4 times its degree, while every child's dimension
drops by one, so the **total weighted degree never grows**.
Discard every terminal point outside X. Every actual component
of X must occur among terminals (otherwise not all X was covered),
and multiplicity/overlap in this tree only overcounts. This
proves the all-field inequality. The case d=0 is already
impossible by projecting onto rank-one diagonals; d=1 is
included and gives the same contradiction.

## 3. Frobenius improves the exponent in every fixed positive characteristic

For the same rank-one R, for distinct \(1,b,c\) one has
\[
 e_1^3=e_1^2(e_1-e_b)+R_{1b}R_{b1}(e_1-e_c)+R_{1b}R_{bc}R_{c1}.
\]
This polynomial identity holds over every field. Thus both
\(e_1^2\) and \(e_1^3\) lie in the graded algebra generated by
scalar-quotiented coordinates. Products give **every**
\(e_1^n\) for \(n\ge2\) in the corresponding homogeneous
degree n. In particular \(\beta_{ij}^p\) is a homogeneous
degree-p polynomial in \(x_j\) for every fixed prime p, with
no requirement \(w\ge p+1\).

Write \(z_j=x_j^{1/p}\) coordinatewise. Frobenius surjectivity
on the algebraic closure shows each row \(\beta_i\) is an
evaluation of a degree-p homogeneous polynomial in \(z_j\),
taking p-th roots of its fixed coefficients. The same space
contains the d feature evaluations, given by the coordinate
p-th powers of \(z_j\). Hence its dimension is at least k+d
and at most \(\binom{d+p-1}{p}\), as claimed. This substitutes
the scalar-quotient square/cube identities for a principal
minor of size p+1 and works at width **three** for all p.
In characteristic zero the Frobenius shortcut is unavailable;
use the normalization/Bézout proof, not a purported
field-characteristic transfer of the square-root argument.

## 4. Small sanity and exact/border distinction

For d=2 the quartic inequality gives k≤2, and k=2, r=4 is
in fact impossible at width3 over any field. Each of the two
output routing rows needs at least 3 supported gates for its
own rank3 diagonal. At the opposite position it is a zero
linear combination of S dyads, \(|S|\ge3\).
Writing those terms as \(A\mathrm{diag}(\lambda)B^T=0\)
gives \(\operatorname{rk}A+\operatorname{rk}B\le |S|\)
on the support because the coefficient diagonal is invertible.
The \((4-|S|)\) remaining terms add at most \(2(4-|S|)\)
to the combined left/right ranks. This is at most 5,
contradicting both ranks at least3 for the opposite desired
diagonal. Thus border optimality r=k+2 need not be realized by
an exact tape even before asymptotics. This exact obstruction
does not survive degenerate coefficient arrays by itself;
the stated border theorem has a different proof.

The nearest geometry is the simultaneous rank viewpoint and
the usual projected rank-one Segre. The use of normalization
and Bézout here is elementary; the specific all-field separation
is a statement only about this diagonal-completion architecture.
No full square exponent or publication.


Finite controls in `replay_multilane_private_exact_normalization.py`
check 425,748 exact square/cube, projected-linear multiplication,
Frobenius and quartic values over Z and F2/F3/F5/F7/F11/F101 on
rank-one blocks of widths 3–7. They test the algebraic identities
and the small support arithmetic, not the normalization theorem.
