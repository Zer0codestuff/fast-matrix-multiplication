# The width-two affine-incidence circuit, with complete near-output linear work

**Scope.** Write \(Q=3^m\) and take all sufficiently large \(m\). The
operator takes two independent lanes at each physical line \((a,b)\)
and physical point \((x,y)\), and requests the width-two inner product
at exactly \(y=ax+b\). Over every field of characteristic different
from 3, or more generally every unital associative data ring with 3
invertible, the same operator admits
\[
  Q^3+O(Q^{3-.012}) \quad\text{ordered data-times-data products},\qquad
  O(Q^3\log Q)\quad\text{total scalar arithmetic operations}.
\]
Fixed central scalings count as one scalar operation, but are not
data-times-data products. The theorem is exact, with no sparsity
promise on either input or on unrequested outputs. The data ring need
not be commutative. Arithmetic counts concern the nonuniform arithmetic
circuit once its fixed constants and wirings are chosen; we assert no
near-output RAM setup, coefficient bit complexity or measured wall time.
In characteristic 3 or over \(\mathbb Z\) the previously proved product
count still holds, but the complete linear ledger below is not asserted.
There is no claim of polynomially growing width in this note.

The new step is the bank-to-output correction. It uses a different
symmetry on each of the two channels. Fixed spectral matrices are
dense-multiplied only against one varying operand; hence their
arithmetic work is charged, but no new data-times-data product is
introduced. The asymmetric dense result used at this **linear**
subroutine is prior art, not a finding of this note.

## 1. Physical matches, ledger, and two anchored channels

Reuse the audited ternary geometry in
[ordinary divisors](RR-ORDINARY-DIVISORS-AND-GENUS-OVERSHOOT.md)
§§1–2 and [packed roles](RR-PRODUCT-PALETTE-AND-PACKED-ROLES.md)
§2. Let \(K=\mathbb F_Q\), \(\pi:K\twoheadrightarrow M=\mathbb
F_3^{6n}\), \(n=\lfloor4.3m/165\rfloor\), and \(V\le K\) the
lifted code of dimension \(d\), the largest even integer \(\le .466n\).
Put \(k=|V|=3^d\), \(\theta=6(4.3/165)\), and \(T=\ker\pi\).
Write each requested entry as \(g=(a,x,b)\) with point
\((x,y)=(x,ax+b)\). Its type is \(t=\pi(x)-\pi(a)\). Choose
nonzero \(s_t,r_t\) from the common RR type fibre with \(u_t=s_tr_t\)
in the fixed-size product palette. The matching of \(g\) consists of
\[
    a_v=a+s_tv,\quad x_v=x+r_tv,\quad
    b_v=b-s_txv-u_tv^2/2,\qquad v\in V.                 \tag{1}
\]
The two legs are injective in \(v\). The type is unchanged because
\(\pi(s_tv)=\pi(r_tv)\), and reanchoring at \(v'\) then \(v\) equals
moving by \(v+v'\) literally: the extra term in \(b\) is
\(-s_t r_t v'v\). Thus (1) partitions the \(Q^3\) requested entries,
exactly \(k\) per matching. The label \(1/2\) is in \(K\), not the
data ring.

In one matching let \(S_A=\sum_i A_{i0}\), \(S_B=\sum_i B_{i0}\).
Use \(S_AS_B\) once, and one private
\((S_A-A_{i0}+A_{i1})(S_B-B_{i0}-B_{i1})\) for each index \(i\).
The shared product minus the private equals the desired output
\(A_{i0}B_{i0}+A_{i1}B_{i1}\) plus
\[
 \sum_{j\ne i} (A_{i0}-A_{i1})B_{j0}
       +\sum_{j\ne i} A_{j0}(B_{i0}+B_{i1}).              \tag{2}
\]
This follows by ordered distribution; no factors commute. The first
bank channel \(H_L\) is anchored at the output line; the second
\(H_R\) at the output point. Each bank key is a literal physical line
and point with the indicated linear forms.

For the \(H_L\) crossing from position \(v\) to \(v+\lambda\), the type
is \(t+\pi(r_t\lambda)\) and the physical residual \(e=y-ax-b\)
is \(u_t\lambda^2/2\), as is seen by reanchoring at \(v\) and using
\(y_\lambda=y+a r_t\lambda+u_t\lambda^2/2\). For \(H_R\) reverse
\(\lambda\), with the same offset bound. For each nonzero code word
of weight \(j\), one of the two roles vanishes in each of \(j\) places,
hence a \(3^{-3j}\) fraction of physical types, and at most the fixed
palette number of offsets. Uniting the allowed type/offset pairs
gives a translation-invariant **superset** bank. For given type and
offset there are exactly \(Q^3/|M|\) physical pairs: choose \(a,b\),
choose \(x\) in the prescribed type coset, and then \(y=ax+b+e\).
The weighted enumerator of the chosen code has
\[
  \sum_{\lambda\ne0}3^{-3\operatorname{wt}(c_\lambda)}
  \le (3^d-1)(29/81)^n
\]
by the already audited uniform-generator/conditional-expectation
argument (a bound below 1 also excludes a nonzero kernel).
This prices each bank in \(O(Q^{3-\eta_B})\) with
\(\eta_B=(\log_3(81/29)-.466)(4.3/165)>.01222\).
Shared products cost \(Q^3/k\) with exponent saving
\(\eta_P=.466(4.3/165)>.01214\), and private ones are exactly \(Q^3\).
Bank gate inputs cost \(O(1)\) additions each. Floor errors affect only
constants because \(d=.466 n+O(1)\).

## 2. Two linear convolutions instead of explicit bank lookups

A label motion \(U=U(A,X,B)\) sends lines and points by
\[
 (a,b)\mapsto(a+A,b-Xa+B),\qquad
 (x,y)\mapsto(x+X,y+Ax+AX+B).
\]
Its action on triples is \(g\mapsto(a+A,x+X,b-Xa+B)\).
Direct substitution preserves the residual \(e\) on *every* physical
pair. If \(\pi(A)=\pi(X)\), it preserves type. Furthermore it commutes
with (1) on each type: the two intercept calculations differ on
neither side after using \(x'=x+X\) and
\(-X(a+s_tv)=-Xa-Xs_tv\). Thus exact matchings and both ordered banks'
routing are equivariant under all such motions. This argument uses
actual reanchoring, not simply invariance of the set of slopes.

For the left channel fix a physical line \(i=(a,b)\); \(U_i=
U(a,a,b)\) sends the origin line to it. On the origin line the
motions \(U(0,h,0)\), \(h\in T\), fix the line while shifting all
incident or bank points' abscissae by \(h\) and leaving their ordinate
unchanged. For each type \(t\), pick one \(x_t\) with \(\pi(x_t)=t\).
The \(Q\) outputs at \(i\) are uniquely \(U_iU(0,h,0)(0,x_t,0)\)
indexed by \((t,h)\). Bank pairs at the origin line are a disjoint
union of free \(T\)-orbits, each fixed by its other endpoint's
projected abscissa and ordinate. They are the same \(R_L\) orbit
labels for every \(i\) by transport. Their exact count for the
superset bank is \(R_L=|H_L|/(Q^2|T|)\), and similarly on the right
\[
                      R_L,R_R=O(|M|Q^{-.012}).          \tag{3}
\]
No truncation in \(h\) or pay-as-you-go data choice is involved.

Choose one representative in each bank orbit. All bank values
in orbit \(e\), transported to line \(i\), give a data array
\(F_{e,i}(h)\) with \(h\in T\). Let \(C_{t,e}(\delta)\) be the
integer number of uses of position \(\delta\) from orbit \(e\)
in (2) for the normalized output \((0,x_t,0)\). Equivariance
then gives the correction at \((i,t,h)\) exactly:
\[
                       \sum_{e,\delta} C_{t,e}(\delta)
                                      F_{e,i}(h+\delta).       \tag{4}
\]
The coefficients do not depend on \(i\) and are fixed before
data. For the right channel use \(i=(x,y)\) and instead
\(U_i=U(x,x,y-x^2)\), sending the origin point to \(i\).
The free shifts are \(U(h,0,0)\), which fix the origin point,
shift slopes by \(h\), and leave the line intercept unchanged.
Normalized outputs have \(\pi(a)=-t\), \(b=0\). The same
argument proves (3) and (4), now with the other ordered bank
from (2). The key point is that for **both** channels only one
physical vertex is needed at the output; a mixed, unanchored
lane pair would not have this proof.

## 3. Accounting for every linear operation

The additive groups \(K,V,T\) are \(\mathbb F_3\) vector spaces.
Over the data ring use the central free rank-two cyclotomic
extension adjoining \(\zeta\) with \(\zeta^2+\zeta+1=0\).
Because 3 is a unit, the length-3 additive DFT identities hold
with inverse \(3^{-1}\) and compose by radix 3. We can implement
every fixed scalar map on this extension by a constant number
of central operations over the original ring. The ordered
products from §1 themselves are always evaluated in the original
ring, never the extension. Projecting the result to the original
coefficient is exact. Prime characteristic 2 is allowed; this
argument is not interpolation in the label field.

For (4), Fourier transform of all bank arrays costs
\(O(|H_L|\log Q)\). At each character of \(T\), multiply the
fixed \(|M|\times R_L\) matrix with entries
\(\widehat C_{t,e}(-\xi)\) by the \(R_L\times Q^2\) matrix
of transformed bank data. Use the universal integral circuit
of [Uznański, *Thin Matrix Multiplication in O(N²) Time*,
pinned primary](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex),
appendix “Work and product counts below the threshold,” lines
1705–1734 and its universal integral transfer: outer exponents
\(a,b>0\) allow width exponent \(c<ab/(a+b)\) with
\(O(Q^{a+b})\) operations for fixed slack. Here
\[
 a=\theta=.1563636\ldots,\quad b=2,\quad c\le\theta-.012,
 \qquad \frac{2\theta}{2+\theta}-(\theta-.012)>.00066 .
\]
This strict gap absorbs format rounding and all constants in
(3). Every multiplication in that asymmetrical **subroutine**
has a fixed central first form, including its precomputed
constants, hence is a scalar-linear operation on the bank
data. It introduces no bilinear input products even though the
bank data itself is bilinear. Summing \(O(|M|Q^2)\) arithmetic
over \(|T|\) frequencies gives \(O(Q^3)\); the inverse
transforms of outputs cost \(O(Q^3\log Q)\). The right channel
has the same bounds, including the orientation: fixed
Fourier matrices act on bank **values** (not on the input
operand order).

For completeness, compile both matching totals before the
\(Q^3+Q^3/k\) products in §1, rather than count their
input-degree naively. For \(S_A\), choose representatives
\(a_0\) of \(K/s_tV\) for each type \(t\). Center every
matching at its unique slope representative \(a_0\).
The labels are \((t,a_0,x_0,\beta)\) with admissible
\(\pi(x_0)-\pi(a_0)=t\) and \(\beta=b\) at the center.
Take the initial length-\(Q\) DFT in \(b\) for each full
input slope. At a character \(\chi_\omega\) of \(K\), for
fixed \(t,a_0\) and \(\omega\), form the vector on \(V\)
\[
 \widehat A_{a_0+s_tv}(\omega)\,
               \chi_\omega(u_tv^2/2).
\]
Its one DFT on \(V\) gives the required coefficients for
every admissible \(x_0\) by reading the character
\(v\mapsto\chi_\omega(s_tx_0 v)\). This sign convention
uses positive characters for the forward transform in the
physical coordinate: translating input evaluation by
\(-s_tx_0v-u_tv^2/2\) multiplies the transform by the
opposite, positive phase. Inverse DFTs in \(\beta\) yield
the matching sums. There are \(|M|\) types, \(Q/k\)
representatives each, Q frequencies; vector work is
\(O(|M|Q^2\log Q)\), as are the initial transforms bounded
above. The invited lookups and inverse transforms cost
\(O(Q^3\log Q/k)\) because the matching indexing is unique.
For \(S_B\) choose a unique \(x_0\) in each \(K/r_tV\)
coset, use \(y_\lambda=y+a_0r_t\lambda+u_t\lambda^2/2\),
and change the two phases' signs. These are the same
matches by the exact reanchoring identity in §1. Sums are
relabeled by their matchings before executing the common
gates. Both precomputation bounds are \(o(Q^3)\). Finally
\(O(1)\) additions per private gate and per output suffice
once these sums and both correction channels are available.
There are no uncharged \(k\)-term data sums left in this
circuit.

## 4. Replay and comparison

Run `python3 replay_rr_width2_linear_compiler.py`. The finite
fixture uses independent labels GF(9), a nonzero projection
and three distinct steerings; every physical output is
evaluated in the noncommutative ring \(M_2(\mathbb F_7)\).
It checks the group moves/reanchoring, every exact occupied
bank orbit, both banks against independent direct sums,
both chirp transforms, and all 729 ordered outputs.
Replaying the finite fixed-frequency matrices uses ordinary
multiplication; its role is verifying the inputs/outputs and
signs of the asymptotic dense subroutine, not its finite cost.
No asymptotic bank-saving claim on GF(9) is made.

The literal width-two classical implementation uses exactly
\(2Q^3\) products and \(Q^3\) additions. The novelty candidate
here is the simultaneous leading-one product coefficient and
near-output arithmetic, not an exponent gain over the classical
width-two algorithm. Calling Uznański directly on the two
physical sides instead computes \(Q^4\) outputs; output-size
complete rectangles in this one-coordinate affine incidence
graph are stars (it is \(C_4\)-free). The broader physical
black-box bound in C935 at fixed width cannot separate a
leading constant here. The delicate width/rank claim is only
on the full one-shot mask, not a power or vector-intercept
family, for which C933 already gives a stronger dense
rectangle alternative. The arbitrary-mask ordinal theorem
at density exponent \(\epsilon<2/5\) does not cover this
mask \(E=N^{3/2}\), \(N=Q^2\). Existing selected-entry
algorithms [Alman–Vassilevska Williams](https://arxiv.org/abs/2610.06783)
and [Karingula–Lovett](https://arxiv.org/abs/2610.15663) are
directly relevant: their cited time bounds give no width-two
leading bilinear product price, and they compare bounded-word
rather than ordered ring products. At constant width an
\(O(E)\) time bound alone is trivial. Output-sparse algorithms
with a promise on unwanted entries do not give this operator.
The Heisenberg correction in C936 shares the antecedent
translation law; this note uses the special width-two
anchors to reduce **all** data-linear correction to an
abelian operation. None of these comparisons is a comprehensive
priority claim.
