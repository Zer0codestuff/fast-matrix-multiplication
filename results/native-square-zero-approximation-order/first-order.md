# First order for square-zero lifts: the exact circuit is not enough

Let \(F\) be any field, let \(n\ge2\), and let
\(S\subseteq\operatorname{End}(F^n)\) have dimension \(n-1\).
Assume \(AB=0\) for every \(A,B\in S\). For any basis
\(S_1,\ldots,S_{n-1}\), form the trilinear tensor
\[
 T_S=e_0\otimes I_n+\sum_{j=1}^{n-1}e_j\otimes S_j .
\]
This is the square-zero lift in the minimal first-leg format.
Let \(b=\dim\sum_{M\in S}\operatorname{im}M\) and
\(a=\operatorname{codim}\bigcap_{M\in S}\ker M\). In the
block presentation, these are the actual concise image and
row dimensions, not the padded physical block sizes.
The square-zero condition gives \(a+b\le n\).

**Criterion.** A native \(n\)-slot approximation with first
coefficient order one exists over \(F\) if and only if

1. \(S\) has an exact rank-one circuit over \(F\): it is the span
   of \(n\) rank-one matrices with each \(n-1\) independent;
2. \(a+b=n\), that is, there is no unsupported middle dimension.

The matrix flattening forces width at least \(n\). Exact
width \(n\) at order zero is impossible for nonzero \(S\).
Thus the criterion determines exactly when the joint width
and first-order threshold is attained.

For exact circuits this answers the degree-one question in
[David Ganz, *Minimal border rank of concise tensors is NP-hard
in every characteristic*, Dec. 18, 2026](https://hexagonmath.org/2612.04058v1),
Remark 3.3 and Question 11.5 (second sentence). Both outcomes
occur. In particular his full \(2\times2\) slice space of
Example 3.14 gives a concrete negative instance: there is an
exact circuit of length five, but \(a+b=4<5\). It has native
width five with minimum first coefficient order exactly two,
over every field. This does not resolve the trilinear F2
complexity question in the first sentence of Question 11.5.

## 1. Necessity

Write \(\mathcal O=F[[t]]\), with fraction field \(F((t))\).
Suppose \(n\) rank-one polynomial slots give \(tT_S+O(t^2)\).
After division by \(t\), the zeroth matrix slice \(B(t)\) is
regular and reduces to \(I_n\). Right-multiply all matrix
slices by \(B(t)^{-1}\in\operatorname{GL}_n(\mathcal O)\).
This regular normalization preserves their reductions.

Write the original slot as \(c_s(t)\otimes p_s(t)\otimes q_s(t)^T\)
with \(\alpha_s(t)=[e_0]c_s(t)\), and let
\[
 M_s(t)=\alpha_s(t)p_s(t)q_s(t)^T B(t)^{-1}.
\]
It is integral and \(\sum_s M_s=tI_n\).
Over the fraction field, invertibility of the zeroth slice
in exactly \(n\) slots forces every \(\alpha_s\ne0\) and both
matrices of slot columns/rows to be invertible. Therefore
\(E_s=t^{-1}M_s\) are the rank-one idempotents of one
split diagonal algebra: conjugate by the matrix of slot
columns to the coordinate projectors. For normalized slice \(j\),
its \(s\)-th eigenvalue is
\(c_{sj}(t)/\alpha_s(t)\), where \(c_{sj}=[e_j]c_s\).
These eigenvalues are integral because the normalized slice
has integral entries and the valuation ring is integrally
closed. Their residues are zero: the reduced characteristic
polynomial is \(X^n\), since the reduced slice \(S_j\)
is square-zero. Thus every normalized nonconstant slice is
an integral linear combination of the \(M_s\).

Put \(R_s=M_s(0)\). The \(R_s\) span a space containing
\(S\), have rank at most one, and sum to zero. Since
\(\dim S=n-1\), their span equals \(S\) and their unique
relation is the all-one relation. In particular none is zero
and every \(n-1\) are independent. This gives condition 1,
without appealing to a residue specialization of a
projective circuit configuration where some points might collide.

Factor the actual integral \(M_s\) as
\(u_s v_s^T=(\alpha_s p_s)(q_s^T B^{-1})\).
Both heads are nonzero since \(R_s\ne0\). Let \(U\) have
columns \(u_s\) and \(V\) have rows \(v_s^T\).
Then \(UV=tI_n\), hence \(VU=tI_n\) as well. After reduction,
\(\operatorname{im}U(0)=\ker V(0)\): one inclusion
is immediate, and for the other lift an element to \(x\)
with \(Vx=ty\) integral, so \(x=Uy\). Thus
\(\operatorname{rank}U(0)+\operatorname{rank}V(0)=n\).
The respective ranks are exactly \(b,a\), since the
nonzero rank-one residues span \(S\). This proves condition 2.
No algebraic closure, eigenvector lifting, or Smith form is
needed for this rank identity.

If an exact \(n\)-slot tensor existed, the same normalization
over \(F\) would make every \(S_j\) diagonalizable at once.
A diagonalizable square-zero matrix is zero, contrary to
\(\dim S=n-1\). This proves the order-zero exclusion.

## 2. Sufficiency with literal linear rows

Assume both conditions. Then the common kernel is exactly the
combined image, so split the ambient space into a complement
of dimension \(a\) followed by the image of dimension \(b\).
Normalize the exact circuit to \(\sum_s R_s=0\).
The lower-left blocks have factors \(g_s h_s^T\).
Let \(G\in F^{b\times n}\) have columns \(g_s\) and
\(H\in F^{n\times a}\) have rows \(h_s^T\).
They have full possible rank and \(GH=0\), so
\(\ker G=\operatorname{im}H\).

Choose a left inverse \(X\) of \(H\).
Then \(Q=[X;G]\) is invertible: a vector in its kernel
would lie in \(\operatorname{im}H\) and also in \(\ker X\).
Write \(Q^{-1}=[H,Y]\).
For a slot \(s\), take the column and row
\[
 p_s(t)=\binom{t X_{\cdot s}}{G_{\cdot s}},\qquad
 q_s(t)^T=(H_{s\cdot},tY_{s\cdot}).
\]
Their rank-one matrices sum to \(tI_n\) exactly, by
\(XH=I_a,\ XY=0,\ GH=0,\ GY=I_b\).
Their constant lower-left blocks are exactly the circuit
matrices. Write \(S_j=\sum_s d_{js}R_s\).
The first-party row \(e_0+t\sum_j d_{js}e_j\)
provides the wanted tensor as coefficient of \(t\), with
zero constant coefficient. Every individual factor is
linear in \(t\), including over F2; no divisions by \(t\)
occur in the actual tape.

## 3. Explicit positive and negative families

* For \(a=1,b=r\), the single-column space of dimension
  \(r\) has exact circuit \(e_1,\ldots,e_r,-\sum_i e_i\).
  Here \(n=r+1=a+b\), so order one occurs even for every
  \(r\ge2\), in the question's nontrivial range.
* An unpadded \(2\times2\), dimension-three example valid
  in characteristic two uses the four rank-one matrices
  \(E_{11},(e_1+e_2)e_2^T,E_{21},(e_1+e_2)(e_1+e_2)^T\).
  Over F2 their sum is zero, every three are independent,
  and their concise row+column dimensions are four.
* For the whole \(2\times2\) slice space the four matrix
  units and \(-\mathbf1\mathbf1^T\) form a length-five
  circuit over every field. Its lifted size is \(n=5\)
  but its concise row+column sum is four. Thus no first-order
  tape of width five exists, even after extending the
  field. Ganz's Proposition 3.2 supplies the order-two
  width-five tape. In general his same upper makes the
  optimum first order **exactly two** for every padded
  exact circuit, not just this example.

## Prior and replay

The decisive comparator is Ganz's Dec. 18 primary preprint
linked above: Definition 2.1 calls the first nonzero
parameter order the "approximation degree"; Proposition 3.2
gives order two despite exact circuit data, and Remark 3.3
explicitly leaves its universal improvement to one open.
Here the padded obstruction and unpadded construction decide
that question in both directions. The geometric circuit
closure criterion in Ganz is not replaced by this native
order-one classification. Also checked
[Ganesh–Koiran–Oliveira (2026)](https://arxiv.org/abs/2608.10179)
for the first-order/error-degree distinction and
[Bläser–Lysikov](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2016.19)
for algebra smoothability. The GitHub and primary 2025–26
search found no matching first-order criterion.
This is not a new ordinary square matrix multiplication
algorithm or a fixed-trilinear hardness result.

Run `bash replay.sh`. The first-order verifier checks the literal ordered
tape coefficients for unpadded circuits, including examples with both
side ranks at least two and small residue fields, and a
padded order-two witness for the full \(2\times2\) slice
space in size five. On the padded witnesses it checks
that the five residue matrices form an exact circuit of
span dimension four on the two active coordinates of
each side. Their order-one impossibility follows from
the general rank identity in §1, not from search.
