# C935 — Sharp exponent for one-shot dense-call compilers on affine incidence

**Claim, scoped to the C908 black-box model.** For **every** \(C_4\)-free bipartite mask with \(e\) outputs and width \(w\), over any data coefficient field, every coordinate-preserving physical dense-call compiler pays at least
\[
 \max\left(e,\frac{e\,w}{1+w^{1/4}}\right).
\]
Calls may overlap, compute arbitrary off-mask entries, split or linearly transform lanes at each physical vertex, and linearly recombine their outputs. They are charged the full dense format rank separately; this is **not** a lower bound for arbitrary tensor rank, for physical-row/column embeddings that mix distinct vertices, or for a globally shared internal gate list. The one-shot width-\(w\) RR mask algorithm is not in this model.

For affine label fields \(K=\mathbb F_Q\) with intermediate subfield \(\mathbb F_s\subset K\), \(w=s^2\), the \(\Theta\)-exponent \(Q^3w^{3/4+o(1)}\) is sharp as \(s\to\infty\), even by exact all-ring dense calls. No assumption \(Q=s\); for every fixed extension degree \(m\), this gives the polynomial-width exponent \(w=Q^{2/m}\), including arbitrarily thin widths by taking \(m\) large. The lower itself is valid at every width and for all prime powers.

## Lower bound

For a call with outer sides \(M\ge N\), let \(e_c\) be the number of specified edges inside its physical rectangle. As in C908, counting left-side common neighbors of two right-side vertices gives \(e_c(e_c/M-1)\le N(N-1)\), hence \(e_c\le M+N\sqrt M\). Let \(h'=\min(h,w)\) be the effective cap on its contracted lanes. Rank is at least the rank for the dense restriction of width \(h'\); assume \(h'>1\) initially and put \(a=\log_{h'}M\), \(b=\log_{h'}N\), \(t=a+b\). By [Williams' sharp dense fixed-format bound](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf), as reduced explicitly in C934 §1, the call price is at least
\[
 R_c\ge MN(h')^{(1-t/4)_+^2}.
\]
Thus \(M h'/R_c\le1\) by the independent input flattening, and
\[
  \log_{h'}\frac{N\sqrt M\,h'}{R_c}
    \le 1-\frac a2-(1-t/4)_+^2
    \le 1-\frac t4-(1-t/4)_+^2
    \le \frac14.
\]
The second step uses \(a\ge b\). For \(t\le4\), the last expression is \(z-z^2\) for \(z=1-t/4\); for \(t\ge4\) it is nonpositive. If \(h'=1\), the output flattening gives \(e_c h'/R_c\le1\) outright. In all cases \(e_c h'/R_c\le1+w^{1/4}\).

Project onto each physical required pair's two width-w inputs in the purported bilinear output identity. Within a call only the cell at that physical pair contributes, of matrix rank at most \(h'\). Since final matrix rank is w, the sum of those caps covering each edge is at least w. Summing this projection constraint yields \(ew\le\sum_c e_c h'_c\le(1+w^{1/4})\sum_c R_c\). The independent output flattening is \(e\). No finite-format-to-varying-ratio limit is needed: the Williams theorem uses exactly the integer sides' logarithms.

## Matching upper along subfield scales

Let \(L=\mathbb F_s\) and choose representatives \(a_0,x_0,\zeta\) for three independent additive cosets of \(L\) in \(K\). For every choice, issue a complete \(s^2\times s^2\) dense call, using the following available physical line-side and point-side vertices:
\[
 \big\{(a_0+t,\ \zeta+b'-x_0t):t,b'\in L\big\},
 \qquad
 \big\{(x_0+z,\ \zeta+y'+a_0x_0+a_0z):z,y'\in L\big\}.
\]
A pair in this rectangle belongs to the original mask if and only if \(y'=b'+tz\). Hence exactly \(s^3\) prescribed outputs appear in the rectangle, and all others may be discarded. Conversely a prescribed output determines the cosets \(a_0,x_0\) from a,x, then determines the unique \(\zeta+L\) from \(b+x_0(a-a_0)\), and determines the two residual intercepts \(b',y'\). Thus all \(Q^3\) prescribed outputs partition into \((Q/s)^3\) disjoint-output blocks. Repeated inputs across different calls are permitted and not counted as savings.

Since width is \(w=s^2\), each call is square \(s^2\)-order matrix multiplication. The exact universal dense upper from [Uznański's corollary for widths above the thin threshold](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex) costs \(s^{9/2+o(1)}\) arithmetic operations, hence no more product gates; the Universal circuit statement includes all rings and treats the product as ordered. Multiplying by the number of blocks gives \(Q^3s^{3/2+o(1)}=Q^3w^{3/4+o(1)}\). At every fixed \(m\), \(s\to\infty\), this is a genuinely matching exponent for the compiler model. It is not a new dense exponent.

## Reproduction

The companion finite fixture builds the ambient field with polynomial reduction, verifies the fixed-point subfield, and checks complete physical cover with no repeated required edge. It tests \((Q,s)=(4,2),(8,2),(9,3),(16,4)\), including true non-prime subfield. C934's independent pilot covers the dense rank inequality used above.

