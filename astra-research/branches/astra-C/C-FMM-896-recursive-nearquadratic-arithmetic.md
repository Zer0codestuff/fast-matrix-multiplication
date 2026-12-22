# C896 · Keep leading 1 in products and quasi-quadratic total arithmetic simultaneously

**Corollary of the audited C893 product theorem; arithmetic scheduling proof below.** For every fixed \(0<\alpha<\frac14\log_2(4/3)\), ordinary \((N\times w)(w\times N)\), \(w\le N^\alpha\), has an exact deterministic recursive algorithm over every associative unital ring that uses \(N^2+o(N^2)\) actual ring products and \(O_\alpha(N^2(\log N)^{C_\alpha})\) total ring operations for some constant \(C_\alpha\). No interpolation, division, commutation, or border passage. This is a separate scheduling tradeoff: it does not claim C893's power-saving product overhead at the same time as the polylog arithmetic bound, or a sharp practical runtime. The one-layer sparse correction decoder of C893 is **not** being assumed fast.

## 1. Base size that grows slowly, honest linear-operation price

Fix \(\alpha<\beta'<\beta<\frac14\log_2(4/3)\). Take integer base outer side \(B=\lceil(\log N)^M\rceil\) with fixed \(M\) sufficiently large (below), and base inner side \(w_0=\lfloor B^\beta\rfloor\). For all large N we have \(w_0\ge B^{\beta'}\). By C893 choose the signed-ternary base circuit with \(R\le B^2(1+O_\beta(B^{-\eta}))\) data products for some \(\eta>0\). Its exact known product list has \(R\ge B^2\) by field flattening (this is a count of the characteristic-universal signed list). The crude full additive price \(A=O_\beta(B^4)\) suffices: for each of the \(O(B^2)\) products, each factor uses at most \(B^2\) distinct signed coordinates; each of \(B^2\) output sums contains at most R product terms. Start signed sums at zero and use additions and subtractions, no scaling beyond signs. This price is valid for any decoder layout. Encoding the base circuit by the explicit C893 construction uses \(B^{O(1)}\) other deterministic preprocessing, polylog in N.

## 2. Block substitution with no commutation

Let \(P_t\) denote the size \(B^t\times w_0^t\) by \(w_0^t\times B^t\) product. Treat both inputs as base-shaped arrays of conformal blocks. In the base bilinear identity replace each A entry by a \(B^{t-1}\times w_0^{t-1}\) block and each B entry by a \(w_0^{t-1}\times B^{t-1}\) block. The bilinear ordered monomial search-and-replace is valid by distributivity of **rectangular block** multiplication; it does not require the two block sizes to be equal or the matrix entries to commute. Every top product becomes exactly one recursive call \(P_{t-1}\); all linear input and decoding combinations are entrywise block additions/subtractions. The full scalar-product count is \(R^t\), and the additions/subtractions satisfy
\[
  \operatorname{Add}(t)\le R\,\operatorname{Add}(t-1)+A B^{2(t-1)}
                        \le t A R^{t-1}.
\]
The second inequality follows by induction from \(B^2\le R\) and \(\operatorname{Add}(0)=0\). The corresponding expanded scalar bilinear formula also stays signed ternary: each new coefficient in a rank-one factor is the product of signed-ternary base coefficients on its tensor-product digit coordinates, with no accumulation of repeated factors. The executed circuit can keep the recursive form.

## 3. Outer-side tiling avoids the overshoot of a single tensor power

Pick the largest \(X=B^t\le N/(\log N)^2\); then \(N/(B(\log N)^2)<X\). The recursive inner capacity is \(w_0^t\ge X^{\beta'}>N^\alpha\) for large N, since B is polylog and \(\alpha<\beta'\). Zero-pad the inner width **up only to this available capacity**; the bound on products and additions prices the entire \(w_0^t\) capacity already. Split the rows and columns into \(X\)-sized blocks, pad only their remainders, and use one \(P_t\) on each block pair with the full padded inner dimension. The block outputs are disjoint, so there is no final accumulation over block pairs. With \(s=\lceil N/X\rceil\), the actual product count satisfies
\[
 s^2R^t\le (N+X)^2(1+O(B^{-\eta}))^t=N^2+o(N^2),
\]
since \(X/N\le(\log N)^{-2}\) and \(t=O(\log N)\) while \(M\eta>2\) can be fixed. Additions are at most \(s^2 R^t\cdot t A/R=O_\alpha(N^2\, B^2\log N)\). Choose \(C_\alpha>2M+1\) if desired. All arithmetic now really is quasi-quadratic even if the single-layer C893 decoder was priced quadratically per output in its tape length.

No stronger leading time constant is obtained: the hidden exponent of the logarithm can be very large for tiny slack \(\beta-\alpha\). This is a standard block-recursion conversion with a near-optimal leading-product **base**, and the simultaneously sparse products, honest arithmetic price and outer tiling are the points of the corollary. Bound \(N^2+O_\alpha(N^{2-\eta})\) remains available from one C893 layer if only product count matters. Literature priority for the combined count is not asserted; all noncommutativity claims use the fixed input orientation \((N\times w)(w\times N)\).
