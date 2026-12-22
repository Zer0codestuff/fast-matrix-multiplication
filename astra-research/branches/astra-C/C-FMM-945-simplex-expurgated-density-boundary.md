# C945 — Growing widths at and just beyond the 8/5 arbitrary-mask density boundary

**Constructive asymptotic statement.** Fix \(0<\gamma<2/3\). Write \(L_N=\log_2N\) and \(H=L_N^{1-\gamma}\). For every prescribed square mask with
\[
             E\ge N^{8/5}\,2^{-H/20},
\]
there is an exact circuit of \(E(1+o(1))\) ordered data products for every \(w\le L_N^\omega\), where \(\omega<\gamma/2\) over all associative unital rings with signed tape, or \(\omega<\gamma\) over any **fixed** positive data characteristic (ordinary prime-subring coefficients). For width that is a fixed positive power of N this makes no claim at \(8/5\). As \(\gamma\uparrow2/3\) the growing polylog width exponents approach 1/3 and 2/3, respectively (strict). The data-ring scope does not include a growing-CRT unbounded or bounded-integer claim for the stronger width: the uniform-prime trace argument of C938 required polynomial matching size, not polylogarithmic.

## 1. Dense bank along an almost-simplex selector

Choose \(d=\gamma\log_2 L_N+O(1)\), even for the signed tape, and \(k=2^d\le L_N^\gamma\) within a fixed factor. In an actual dyadic dense tile \(B=2^L\), choose the \(d\times L\) binary generator columns as \(\lfloor L/(k-1)\rfloor\) copies of the complete simplex set of all nonzero \(d\)-bit columns, plus its r leftover columns (\(r<k-1\)). Each nonzero message hits exactly \(k/2\) ones in every full copy. For the r leftover columns use the probabilistic/conditional-expectation principle: independent uniform columns give the weight for any nonzero message as Binomial(r,1/2), so Hoeffding + union over \(k-1\) messages gives a single choice with all those weights at least \(r/2-O(\sqrt{k\log k})\). For r=0 this assertion just says the copy is complete. A finite deterministic search suffices. For large N there is at least one full simplex copy, giving rank d regardless of those leftovers.

Every nonzero codeword then has weight at least
\[
 L/2+L/(2(k-1))-O(\sqrt{k\log k})-1 .
\]
When \(L\ge .75 L_N\), \(\gamma<2/3\) ensures the error \(\sqrt{k\log k}+\log_2 k=o(H)\); and \(L/(2(k-1))\ge .375H\). Thus the C893/C938 selector sum obeys \(\Psi\le 2^{-L/2-.30H}\) for all sufficiently large N. This is a true stretched-exponential factor beyond \(B^{-1/2}\), obtained without assuming a stronger fixed-rate selector or contradicting the asymptotic half-exponent ceiling for linear selectors at a fixed positive rate. Bad differences use singleton width computations; good differences use full size-k matching cosets exactly as before. The raw monomial bank still costs at most \(B^2w^2\Psi\).

For signed data use the RS private tape at width \(w=o(\sqrt{k})\), giving relative excess \(O(w/\sqrt{k}+w\Psi)\). For fixed prime-power data use C903 §4's private trace tape, split into allowed aux-size sublists with harmless zero padding at the end. Any \(w\le k^{b}\) with fixed \(b<1\) then yields relative private \(O(k^{-\eta}+w\Psi)\) for some \(\eta>0\). The raw monomial bank stays unchanged even in odd characteristic, so no mixed characteristic relative-label assumption is needed. A fixed composite characteristic follows by CRT combining the complete component gate lists at maximal length. As in C941, the signed and raw-bank prime-subring statements also permit fixed arbitrary per-edge central coefficient matrices with no extra **data-data** products, but no signed decoder claim for general matrices.

## 2. C940 ordinal geometry at a tuned subpolynomial scale

Use fixed choices \(a=.01,\ b=.03,\ b'=.02\). For the prescribed mask let \(d_0=\lfloor E/(N 2^{aH})\rfloor\), clone degrees to cap \(d_0\), and take macro side \(n=\lfloor\sqrt E\,2^{-bH}\rfloor\). Pad each side to \(T=nD=\lceil(\lceil E/d_0\rceil+N)/n\rceil n\). Then \(T^2/E\le (N^2/E)2^{2aH+O(1)}\) and \(Td_0=E(1+O(2^{-aH}))\); here \(n\le N\) so rounding is covered. Since \(E\le N^2\),
\[
 E/n^2\ge 2^{2bH}, \qquad
 E/(n d_0)\ge (N/n)2^{aH}\ge 2^{(a+b)H}.
\]
The two-stage weighted-hypergeometric argument C940 works at these scales. The deterministic left clone block degree cap still applies; every right-vertex weight into each left block is at most \(M=O(d_0/n+\log N)\) on a good left partition. Consequently the normalized cell scale \(E/(n^2M)=2^{\Omega(H)}\). Choose \(\xi=2^{-.005H}\), which is larger than the relative total-degree rounding and sufficiently small for errors. Chernoff failure is now \(\exp(-2^{\Omega(H)})\), still dominating all polynomially many cell tests. For example \(\min(E/(n d_0),E/(n^2\log N))\ge2^{.039H}\) eventually from the displayed bounds. Thus \(J=\lceil(1+2\xi)E/n^2\rceil\) ordinal slots suffice per macro cell; \(n^2J/E=1+2^{-\Omega(H)}\).

Take the largest dyadic \(B\le n\,2^{-b'H}\), pad n to n' by tiling, and use the exact signed or prime-subring bank from §1. Then
\[
 L=\log_2B\ge\tfrac12\log_2 E-(b+b')H-O(1)\ge.75L_N,\qquad
 n'^2/n^2=1+2^{-\Omega(H)}.
\]
Populate the j-th position of each base matching with the j-th actual physical edge of every cell, or a zero dummy, and saturate the \(D^2\) ordered tag variants of each raw bank key. There is still no assignment of common tags or use of perfect-match completion. Relative lifted bank is \(O((D^2/J)\,w^2\Psi)\), with \(D^2/J\le T^2/E\). Its base-two log is bounded by
\[
 \begin{split}
 2L_N-\log_2E+2aH+2\log_2w-\tfrac12L-.30H+O(1)
 &\le 2L_N-\tfrac54\log_2E+
             (2a+(b+b')/2-.30)H+O(\log L_N)\\
 &\le \big(\tfrac54/20+.02+.025-.30\big)H+o(H)<-.19H
 \end{split}
\]
eventually, using the hypothesis on E. This is a genuine relative power of \(2^{-H}\), while private excess is a negative fixed power of \(\log N\). The leading count follows on arbitrary masks, not just random or regular ones. Its comparison remains product-only and does not settle any fixed positive width exponent when \(E\) is at or below \(N^{8/5}\).

