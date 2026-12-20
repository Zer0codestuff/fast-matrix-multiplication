# Exact arithmetic block-size barriers for paid selectors

**Stronger companion results:** [Sharp periodic free refunds with no helper](REFUND-PERIOD.md), including the exact width for every block size and no nondegeneracy assumption; [complete three-slot classification](THREE-SLOT.md), including charts whose old output weights are all signs; and [five-slot minimality](FIVE-GATE.md), including exact period 420 for one all-active ordinary chart. [Unitization criterion](UNITIZATION.md) gives a separate complete existence test across arbitrary finite block sizes for constant systems.

A fixed three-slot chart of an **ordinary length-two dot product** gives an exact paid-rank curve with a prescribed divisibility period. There is no bound on that period in terms of the chart's input dimensions and slot count. It can grow exponentially in the bit length of the integer coefficients. The lower bound allows arbitrary Laurent phase mixing and arbitrary noncommuting square selector weights. Every localization \(\mathbb Z_{(p)}\) already attains the best normalized width with a scalar selector. This is a result about a fixed chart and its source pairings, not an ordinary matrix multiplication rank or exponent lower bound.

## 1. Definition and exact statement

Write \(R=\mathbb Z((t))\). To give each slot an \(s\)-dimensional physical row and column, replace each scalar product slot by an independent ordinary outer product \(\langle s,1,s\rangle\). Use the original first and second slot banks, each tensored by \(I_s\), to encode the old inputs. A source output selector now consists of one matrix \(\Theta_i\) per slot. The pairing on the entire source input space is block diagonal, because a native source block never couples different slots. All nondegenerate source pairings are precisely the choices \(\Theta_i\in\mathrm{GL}_s(R)\); **no** common valuation, commutativity, common eigenbasis, bounded power series degree, or regularity restriction is imposed. Its *paid rank* is the ordinary matrix rank of the residual old-old pairing, over the fraction field of \(R\).

For every desired positive integer \(d\) there is such an integral three-slot dot chart whose minimum paid rank at block size \(s\ge1\) is
\[
  p_d(s)=
  \begin{cases}
  s& d\mid s,\\
  s+1& d\nmid s .
  \end{cases}
\]
The optimum has a split paid factorization. It can be attained with integer constant matrices at all sizes \(s\ge2\), and over \(R\) also at \(s=1\). Its exact companion witnesses at sizes divisible by \(d\) commute. With the chart parameter \(M=3^e\), \(d=3^{e-1}\), but all original chart coefficients have \(O(e)\) bits. Thus even a fixed small order or bounded auxiliary block size chosen by chart shape alone cannot always attain the normalized Sylvester floor. At the same time no field-level obstruction or scalar local prime test detects this delay.

## 2. All three source slots really multiply ordinary inputs

For odd \(M\ge3\), put
\[
 A=\begin{pmatrix}1&0&2\\0&1&M\end{pmatrix},\qquad
 B=\begin{pmatrix}2M+1&M&-3M-1\\2&1&-3\end{pmatrix},\qquad
 c=(3,3M+1,1).
\]
The three output weights are all nonzero. Direct multiplication gives \(A\operatorname{diag}(c)B^\mathsf T=I_2\). Both first-two-column minors are unimodular and the kernel rows are \(A_\perp=(-2,-M,1)\), \(B_\perp=(1,1,1)\). Equivalently, before the unimodular \(B\)-gauge one can use \(B_0=(I_2\mid-\mathbf1)\), whose old output matrix \(P=\left(\begin{smallmatrix}1&-2\\-M&2M+1\end{smallmatrix}\right)\) has determinant one.

Let \(D=\operatorname{diag}(\Theta_1,\Theta_2,\Theta_3)\). Applying the complementary-kernel identity from [the previous checkpoint](../shared-refunds/LINEAR-FLAGS.md) to \(A\otimes I_s,B\otimes I_s,D\) gives
\[
 \operatorname{rank}\big((A\otimes I_s)D(B\otimes I_s)^\mathsf T\big)
 =s+\operatorname{rank}(Z-2X-MY),\qquad
 X=\Theta_1^{-1},\quad Y=\Theta_2^{-1},\quad Z=\Theta_3^{-1}.
\]
It also identifies the primal and dual cokernels, hence a split rank-zero or rank-one residual gives a split paid factorization. This identity is an application of the classical complementary-nullity theorem, not a new nullity theorem.

## 3. Exact obstruction and witness in every size

If \(Z=2X+MY\), reduce the determinant modulo \(M\). The leading terms of \(\det X\) and \(\det Z\) are units of \(R\), hence have leading coefficients \(\pm1\), and these nonzero leading terms survive modulo \(M\). The congruence \(\det Z\equiv 2^s\det X\pmod M\) therefore forces \(2^s\equiv\pm1\pmod M\). This argument compares determinants directly and cannot be avoided by leading singular matrices, heterogeneous valuations across entries or noncommuting weights.

- Take \(M=2^d+1\). Write \(s=qd+r\), \(0\le r<d\), so \(2^s\equiv(-1)^q2^r\). For \(0<r<d\) the integer \(2^r\) is neither \(1\) nor \(M-1\); therefore the congruence holds exactly when \(d\mid s\).
- Take \(M=3^e\). If \(k\ge0\), cubing a number \(1+3^{k+1}b\), \(3\nmid b\), raises by one the valuation of its difference from 1. Raising such a number to a positive exponent prime to 3 preserves the valuation, by the binomial theorem. Starting with \(4=1+3\) gives \(v_3(4^s-1)=1+v_3(s)\). A number squaring to 1 modulo \(3^e\) is \(1\) or \(-1\), since the two factors of \(x^2-1\) cannot both be divisible by 3. Hence the congruence holds exactly when \(3^{e-1}\mid s\).

**Attaining the floor.** For \(s\ge2\) obeying the congruence, take \(X=I_s\); let \(Y\) be a companion matrix with \(\det Y=1\); and choose \(Z=2I_s+MY\). In
\[
 \det Z=2^s+\sum_{j=1}^{s-1} c_j 2^{s-j} M^j+M^s
\]
the \(c_j\) are arbitrary integer signed coefficients of the monic companion polynomial. For \(s\ge3\), the two coefficients at \(j=1,s-1\) have weight gcd \(2M\), and for \(s=2\) the sole weight is \(2M\). Pick \(\epsilon\in\{1,-1\}\) congruent to \(2^s\bmod M\). The difference \(\epsilon-2^s-M^s\) is divisible by \(M\) and by 2, hence by \(2M\). Bezout supplies exactly the needed coefficients. Both \(Y\) and \(Z\) are unimodular constant matrices. If \(s=1\) is permitted, here \(M=3\); use \(X=1,Y=-1,Z=-1\).

**Attaining one above the floor.** For any \(s\ge2\) not obeying the congruence, take \(X=I_s\), \(Y\) the cyclic shift, and \(H=2I_s+MY\). Keep the first \(s-1\) columns of \(H\) and replace the last by that last column plus \(w\). The determinant changes by a primitive integral linear form \(\ell(w)\): the two extreme cofactors are \(\pm M^{s-1},2^{s-1}\). Choose \(w\) primitive with \(\ell(w)=1-\det H\); in a unimodular coordinate basis starting with \(\ell\), use the first two coordinates \((1-\det H,1)\) and the remaining coordinates zero. The resulting \(Z\) is unimodular, and the dual residual is the nonzero split rank-one matrix \(w e_s^\mathsf T\). At \(s=1\) above the floor take \(X=Y=1,Z=t^{-1}\), so the residual is a unit with lowest coefficient 1.

**Scalar local solutions.** In every \(\mathbb Z_{(p)}\), take \(X=1\) and \(Y=1\) unless \(2+M\) vanishes modulo \(p\); otherwise take \(Y=-1\). At \(p=2\) the first choice always works. In the exceptional odd prime case \(2-M\equiv4\not\equiv0\), so \(Z=2+MY\) is a unit too. The global delay is thus not a failure of any local paid-width test. Classical [Skolem unit specialization](https://www.cs.tau.ac.il/~jarden/Articles/paper74.pdf) already gives finite algebraic-integer enlargements for primitive polynomial unit tests. Our claim is the **sharp degree and rank curve** under arbitrary Laurent block pairings, and its realization in a fixed ordinary product chart, not existence of an algebraic-integer unit specialization by itself.

## 4. Positive refunds, still with the same block-size barrier

The core has three slots and old dimensions two and two, so the floor alone leaves no recovered slice. Add any \(q\ge1\) disjoint genuine dot-two banks, summing all their ordinary outputs to retain one ordinary dot of length \(2+2q\). Each extra bank uses five distinct-projective-ray gates. Use two monomials for \(I_2\) and three transformed gates for another copy of \(I_2\). For the latter, use the displayed \(M=3\) chart, absorb its \(c_i\) into the first mode, apply \(\left(\begin{smallmatrix}1&2\\1&3\end{smallmatrix}\right)\) to the first factors, and apply the inverse transpose to the second. The three resulting first rays have both coordinates nonzero and are pairwise distinct; so do the second rays. No gate can be merged merely by matching one input ray with another, including the first two monomials. Old output weights \((2,2,-1,-1,-1)\) give \(I_2\), while selector weights \((1,1,-1,-1,-1)\) give zero. On enlarging by \(s\) the padded banks can use those signs times \(I_s\). No smaller residual is possible using other padded weights, since the paid residual is block diagonal on the old physical input groups. Thus this all-active chart has the same exact paid-rank curve.

At an admitted block size \(s\), the old product is the ordinary \(\langle s,2+2q,s\rangle\). Its source slots are \((3+5q)\) independent \(\langle s,1,s\rangle\) outer products and a shared helper \(D_s\). The integral Laurent one-slice construction gives a direct summand \(D_{qs}\) for free. This padding does not assert unrestricted rank improvements; its purpose is to realize the sharp obstruction in a chart with a genuine nonzero recovered tensor and no matching-ray gate merge. Disjoint groups with distinct chart parameters similarly give additive unit-rank penalties and a least-common-multiple period for attaining the sum of the floors.

The emitted Laurent circuits use explicit core paid maps. With \(Z=2I+MY\), factor the residual before the second-input gauge as
\[
 \begin{bmatrix}I\\-Y^{-1}\end{bmatrix}
 \begin{bmatrix}MYZ^{-1}&-2Z^{-1}\end{bmatrix}.
\]
For each extra bank, form the cross products of the two tail rows on each side. Their ordinary dot is 1 by the two-row Cauchy–Binet formula, because the tail factors multiply to \(I_2\). The sign on the three tail selector blocks is minus, so reverse one cross product. These produce the entire new \(s\)-coordinate slice per pad, with no paid-column involvement. New input coordinates carry \(t\) and the new output selector \(t^{-2}\); original-output mixed terms then have strictly positive degree. Exact coefficient equality preserves operand order over an arbitrary associative unital data ring.

## 5. Reproduction and comparison

Run python3 -B build.py to generate the finite tapes and the integral-block witnesses. Run python3 -B verify.py for an independent integer and rational replay. It reconstructs the ordinary base chart, checks the determinants of all 88 integer block fixtures by exact Bareiss elimination, tests the paid rank directly by rational row reduction in 78 cases, checks 31,353 dimensions in the two prescribed families, and re-expands every Laurent term of six independently read refund tapes. All 32,060 leading Brent coefficients pass, with no negative leakage. No finite data are used in place of the proofs about all block sizes or all primes.

The benchmark is the fixed-chart paid slice from [Alman and Li, §5.2 and §7.3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html), extended here to arbitrary invertible blocks on the source outer products. The field speedup, complementary-nullity identity and Skolem's theorem are prior art. The new scoped result is a fixed ordinary chart with a sharply characterized periodic matrix-size requirement, exponential in its coefficient bit length, and no such obstruction in any scalar localization. Neither a standard recursive rate nor an unrestricted matrix multiplication exponent is improved. Nothing has been published or pushed.

A separate compact companion constructor bounds every non-leading coefficient by \(M/2+3\), even when the degree is exponential. The replay in compact-replay.log verifies 58 exact homogeneous companion norms (largest size 13,122), with 36 independently expanded dense determinants. It is an upper bound on the height of the witness description, not on the heights of the inverse matrices.
