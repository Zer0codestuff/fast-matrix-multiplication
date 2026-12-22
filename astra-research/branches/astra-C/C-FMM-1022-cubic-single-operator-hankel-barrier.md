# C1022. A cubic single-operator realization cannot save any product for short MM

Private architecture lower, all characteristics. In a single univariate-algebra compiler for full \(\langle2,2,t\rangle\), suppose the four short-input directions belong to the span of four consecutive powers of one multiplication operator, with arbitrary linear changes of basis and arbitrary long-leg pre/post maps. Then the common hidden state space must have dimension at least \(4t\). This is not a border-rank bound for general decompositions, not a bound for polynomial envelopes of degree at least four, and not an obstruction to degenerations using singular short-basis changes.

More generally let \(A_0,\dots,A_3\) be any ordered basis of \(\operatorname{Mat}_2(k)\). If \(B:k^{2t}\to k^r\), \(C:k^r\to k^{2t}\), and \(J:k^r\to k^r\) satisfy
\[
          C J^i B=A_i\otimes I_t,\qquad i=0,1,2,3 ,
\]
then \(r\ge4t\). No hypotheses on the Jordan form or invertibility of J are used. An initial shift by powers of J can be absorbed into B or C, and any common positive stride amounts to replacing J by a power.

## Proof

For brevity put \(T_i=A_i\otimes I_t\). The two rectangular Hankel stacks factor literally:
\[
 \begin{pmatrix}T_0&T_1\\T_1&T_2\\T_2&T_3\end{pmatrix}
  =\begin{pmatrix}C\\CJ\\CJ^2\end{pmatrix}\begin{pmatrix}B&JB\end{pmatrix},
 \qquad
 \begin{pmatrix}T_0&T_1&T_2\\T_1&T_2&T_3\end{pmatrix}
  =\begin{pmatrix}C\\CJ\end{pmatrix}\begin{pmatrix}B&JB&J^2B\end{pmatrix}.
\]
Thus both ranks are at most r. Each of these stacks is the corresponding two-by-two-block scalar-width stack tensored with \(I_t\). It suffices to show not both scalar-width ranks are less than four.

If both are deficient, choose nonzero paired column directions \((x,y)\), row directions \((\alpha,\beta)\) in the two kernels. They satisfy
\[
 A_i x+A_{i+1}y=0,\qquad
 \alpha A_i+\beta A_{i+1}=0,\qquad i=0,1,2.
\]
The two vectors x,y are independent: if nonzero but collinear, the four images of a fixed line under the \(A_i\)'s all belong to a line by the recurrence, contrary to spanning the full endomorphism space. If one vector is zero, three independent \(A_i\)'s would kill the other, impossible since the space of maps killing a fixed nonzero vector has dimension two. Similarly the two rows \(\alpha,\beta\) are independent. Use these as the column and row bases in each of the four matrices, writing its entries \(a_i,b_i;c_i,d_i\). The column equations give \(a_i=-b_{i+1},c_i=-d_{i+1}\) and the row equations give \(a_i=-c_{i+1},b_i=-d_{i+1}\). Thus \(b_i=c_i\) for i=0,1,2,3, including the two endpoints by the overlap of index intervals. All transformed matrices lie in the three-dimensional space of symmetric two-by-two matrices, contradictory to independence. No division by 2 was used.

The same lower holds for a limit of such moment factorizations when the four chosen physical slice directions have a limiting basis on the short leg; the matrices then have the displayed limiting form and the ranks of both stacks cannot increase on specialization. Without the limiting-basis condition a degeneration can avoid the argument.

The bound is sharp as a state dimension across this architecture: take mutually orthogonal B input-position and C output-position blocks over a polynomial algebra, or simply the direct sum of t width-one realizations. At width one, take \(J\) the length-four nilpotent shift of basis \(e_0,\ldots,e_3\); send the two inputs to \(e_0,e_2\), and read the outputs at \(e_2,e_3\). The four moments, ordered i=0,1,2,3, are \(E_{12},E_{22},E_{11},E_{21}\), all distinct.

Prior boundary: the Hankel factorization is the classic Ho–Kalman realization interface ([1965 primary record](https://ntrs.nasa.gov/citations/19660046794)); the special End(2) full-rank disjunction above is the scoped diagnostic applied here. It is independent of the F794 general-commuting exact obstruction at \(3t\), and bigger state dimensions in this note are paid in exchange for the stricter single-cubic-operator hypothesis.

Independent finite replay enumerated all 20,160 ordered bases of \(\operatorname{Mat}_2(\mathbb F_2)\): rank pairs (3,4), (4,3), (4,4) occurred 2,304, 2,304, 15,552 times, and no deficient pair on both stacks. Replay digest 0aef8d3b….
