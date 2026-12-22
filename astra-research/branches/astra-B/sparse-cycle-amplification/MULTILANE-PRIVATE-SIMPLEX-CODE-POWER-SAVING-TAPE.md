# Exact projected tapes for every fixed width: simplex codes give sub-square-root private overhead

## 1. Statement

Fix width \(w\ge3\), take \(h=\lceil\log_2 w\rceil\), and put
\(m=2^h-1\), \(t=2^{h-1}-1\). Over every associative unital data ring
with centrally invertible 2, there is an exact projected matching tape
for \(k\) independent width-\(w\) dot outputs with
\[
  r=k+O_w(k^{t/m}),\qquad \frac{t}{m}
       =\frac12-\frac1{2(2^h-1)}<\frac12 .
\]
For \(w=5,6,7,8\) the exponent is \(3/7\), and for \(9\le w\le16\)
it is \(7/15\). At \(w=4\) this recovers the cubic order from C's
separate Boolean-majority tape; at \(w=3\) the older Boolean-cubic tape
has the slightly lower \(d=n\) than our \(d=n+1\).

The pregates and decoder (after the gate's crossings are removed) both
cost \(O_w(k)\) linear operations. The exact ordered bank is not included
in this estimate: different-position coefficients must be removed by a
separately paid correction. No claim follows here about global matrix
multiplication exponent, ordinary tensor rank of a whole sparse mask,
or general all-ring divisibility. All ring multiplications in the tape
are ordered \(A\) then \(B\).

## 2. A rank-one alphabet in any Boolean cube of dimension \(s\in(t,m]\)

Let \(P_s\) be the \(h\times s\) binary matrix obtained by choosing
\(s\) distinct nonzero columns of \(\mathbb F_2^h\), for example the first
\(s\) in integer order. In the full \(m\)-column matrix, any nonzero
binary row combination has exactly \(2^{h-1}\) ones, since the nonzero
vectors in the affine hyperplane with dot product 1 are precisely half
of \(\mathbb F_2^h\). Puncturing \(m-s\) columns leaves at least
\(2^{h-1}-(m-s)=s-t>0\) ones, so \(P_s\) still has rank \(h\).

Write \(\chi_b(z)=(-1)^{b\cdot z}\) for the integral sign associated to
Boolean \(z\in\{0,1\}^s\). Choose \(w\) distinct syndromes
\(c_1,\ldots,c_w\in\mathbb F_2^h\). For each \(z\) define the \(w\times w\)
diagonal matrix having entries
\[
 D_\ell(z)=\chi_{\bf1}(z)\mathbf1_{P_s z=c_\ell}.
\]
It has at most one nonzero entry, always a sign. Unused syndromes just
give a zero matrix. Elementary character orthogonality (a product of
\(h\) two-point sums, with division by \(2^h\)) gives
\[
 D_\ell(z)=\beta(z)+L_\ell(z),\qquad
 \beta(z)=2^{-h}\prod_{j=1}^s(1-2z_j),\qquad
 L_\ell(z)=2^{-h}\sum_{a\ne0}(-1)^{a\cdot c_\ell}
                       \chi_{{\bf1}+aP_s}(z).
\]
Every \(L_\ell\) is a squarefree polynomial of degree at most \(t\):
the last exponent vector has at most \(s-(s-t)=t\) nonzero entries.
It is important that the common term is **independent of the syndrome**,
including when fewer than all syndromes are selected. Its leading
monomial has coefficient \(2^{-h}(-2)^s\), a unit.

## 3. Combine all degree layers in one exact tape

Fix \(n\ge m\). Let \(\mathcal S\) be a downset of subsets of \([n]\)
containing all sizes \(0,\ldots,t\) and a selection \(\mathcal P\) of
high-size sets \(t+1,\ldots,m\). For every requested \(k\) take the first
\(k\) high sets by nondecreasing size for suitable \(n\), so low sets and
all other subfaces are present. There is one tape gate per \(S\in\mathcal S\)
and one output position per \(T\in\mathcal P\). Use \(z=(\mathbf1_{j\in S})_{j\in T}\)
in Section 2 for the local leg at position \(T\) inside gate \(S\).
Include just its nonzero signed A lane and unsigned B lane, if any.
The gate multiplies the respective two sums. Its equal-position slice at
\(T\) is \(D(x(S)|_T)=\beta_T(x(S))I_w+\operatorname{diag}(L_T)\),
where \(\operatorname{diag}(L_T)\) is a linear combination of the
**shared** \(d=\sum_{j=0}^t\binom n j\) feature rows.

The rows consisting of these low monomials together with
\(\beta_T\) for all selected higher \(T\) form a basis, since their
transition to the inclusion matrix \(\mathbf1_{U\subset S}\) is
triangular with diagonal entries 1 or \(2^{-h}(-2)^{|T|}\).
Consequently choose the dual decoder annihilating the low monomial rows
and giving the Kronecker identity on the scalar rows. This gives
the stated output on every diagonal input-position pair, with the
remaining literal ordered different-position raw-lane products charged
to the bank. For full grades \(k=\sum_{s=t+1}^m\binom ns\),
\(r=\sum_{s=0}^m\binom ns\); for arbitrary \(k\), take the smallest
appropriate \(n\ge m\), giving the same asymptotic ratio.

For explicit and linear-time decoding on cleaned gate values, define
\[
 b_{U,S}=(-1)^{|U|-|S|}\mathbf1_{S\subset U},\qquad
 W_{T,S}=\sum_{\substack{U\in\mathcal P\\U\supset T}}
               (-1)^{|U|-|T|}2^h(-2)^{-|U|}\,b_{U,S}.
\]
Indeed \(b_U\beta_V=2^{-h}(-2)^{|U|}\mathbf1_{U\subset V}\), and then
the signed interval sum in the decoder is 1 exactly when \(T=V\).
The \(b_U\) annihilate all low features. The computation first takes
the Boolean inclusion difference at each \(U\), then passes the
proper scaled values to each high subface \(T\subset U\). Both steps
use at most \(2^m\) actions per \(U\), with \(m\) fixed.

The pregates also have linear work even though they may be dense:
expand the **static truth table** of each signed syndrome coefficient
on the A arm and each unsigned syndrome indicator on the B arm as a
multilinear polynomial in the at most \(m\) local feature bits. Its
coefficients are integers by Boolean Möbius inversion. Accumulate each
input scaled by its polynomial coefficients into at most \(2^m\)
shared subface accumulators on that arm; each gate then adds just the
accumulators of its at most \(2^m\) subfaces. This does not compute
or charge any ordered bank product; it is only an exact linear map.

## 4. Replay and limitations

Run python3 private_simplex_code_power_saving_tape_replay.py from the local
folder. It checks all rank-one lane choices on all short puncturings,
the low-degree Fourier coefficients, exact projected routing in several
widths and grades, the fast pregates, and actual ordered matrix-ring
products with crossings removed. This construction is local and full
rank/product arithmetic comparisons for a graph mask must price the
crossings. For unbounded \(w\), constants \(2^m\) are not uniform and
no such complexity is claimed.
