# C933 — Dense prior art subsumes the vector and fixed-power corollaries

**Correction to scope of C932 (not a defect in the RR proof).** The fixed affine tensor powers and the entire vector-intercept family with at least two slope coordinates already follow by disjoint-output rectangle partitions from publicly available dense thin multiplication, at much larger widths and with an arithmetic bound. The original one-coordinate affine-mask result is not subsumed. C932's asymptotic-subrank proof is independent and remains correct.

## 1. Primary dense input

[Uznański, *Thin Matrix Multiplication in O(N²) Time*](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex), dated December 16, 2026: Appendix “Work and product counts below the threshold” (source 1705–1734), and “Changing the product” / Universal circuit theorem (580–608, 2696–2707). Write the outer sides \(X,Y\), \(N=\sqrt{XY}\), \(a=\log X/\log N\), \(b=\log Y/\log N\). For any fixed \(\delta>0\), with \(a,b\) ranging over a compact subset of \((0,2)\) and \(a+b=2\), the width \(w\le\lfloor N^{ab/2-\delta}\rfloor\) admits
\[
  XY(1+O_\delta(N^{-\lambda_\delta}))\text{ ordered products},
      \qquad O_\delta(XY)\text{ arithmetic operations},
\]
with positive \(\lambda_\delta\) and constants uniform in that compact set. The universal statement holds for every biadditive product of abelian groups; in particular, all rings including noncommutative rings and rings without identity. Proper width placement is built into the integer formula: two linear maps may be transposed before substituting the ordered product, not by reversing multiplication in the data ring. For equal sides, this is its Theorem 1.1 at \(\beta<1/2\).

## 2. Arbitrary vector intercept, including coupled scalar intercept

For \(Q\) any prime power, \([H]=I\sqcup J\) with \(|I|=h=\lfloor H/2\rfloor\), \(|J|=k=\lceil H/2\rceil\), \(H\ge 2\), choose the values of \(x_I,a_J\) and a vector \(\zeta\in K^S\). Form a complete physical rectangle with the following rows and columns:
\[
 \big\{(a_I,a_J,\ \zeta-\textstyle\sum_{i\in I}\mu_i a_i x_i):a_I\in K^h\big\},
\quad
 \big\{(x_I,x_J,\ \zeta+\textstyle\sum_{j\in J}\mu_j a_j x_j):x_J\in K^k\big\}.
\]
Every pair in it lies on the original mask. Conversely every required output gives exactly one such pair of sets: its fixed \(x_I,a_J\) are literal coordinates, and its intercepts uniquely fix \(\zeta=b+\sum_{i\in I}\mu_i a_i x_i=y-\sum_{j\in J}\mu_j a_j x_j\). Hence there are \(Q^{H+S}\) blocks, each of size \(Q^h\times Q^k\), partitioning the \(E=Q^{2H+S}\) outputs. Blocks may reuse row or column input variables; that is harmless in an upper bound and never duplicates outputs. No assumptions on independence, nonzero values, or rank of the \(\mu_j\) are needed.

Now \(N=Q^{H/2}\), \(ab/2=2hk/H^2\), and \(a,b\in[2/3,4/3]\). For every fixed \(\alpha<2/9\), \(w\le Q^{\alpha H}\) has a positive, uniform normalized gap \(2(2/9-\alpha)\) since \(hk/H^2\ge2/9\) for all integers \(H\ge2\). Summing the dense bound gives \(E(1+O_\alpha(Q^{-\eta_\alpha H}))\) products and \(O_\alpha(E)\) arithmetic. For all even \(H\), the same holds for any fixed \(\alpha<1/4\). These constants do not depend on \(Q,H,S,\mu\). The operation count is arithmetic, not an assertion about I/O or RAM packing of the whole graph.

For \(H=1\) either \(h=0\) or \(k=0\), so this argument only gives stars, and the dense thin theorem has no useful positive-width savings. The usual one-coordinate affine graph is \(C_4\)-free. The earlier black-box barrier C908 is about precisely this regime and is not contradicted. No claims comparing signed-ternary coefficients of final expanded linear forms follow: the dense alternative is an integral circuit, while the RR construction calls a special signed-ternary product tape.

## 3. Arbitrary bipartite graph powers; no affine hypothesis

Let a fixed bipartite graph be biregular with \(d_L,d_R\ge2\) the degrees of left and right vertices, and let \(e\) be its edge count. In \(G^H\), fix the left endpoint in coordinates \(I\) and the right endpoint in \(J\). The free vertices are any independently chosen neighbors. For each fixed tuple of centers there is a full \(d_R^{|J|}\times d_L^{|I|}\) rectangle, and each required output belongs to exactly one. Width in \(T_{G,w}^{\otimes H}\) is \(w^H\).

Set \(u=\log d_L\), \(v=\log d_R\). For every
\[
 \log w < \frac{uv}{(\sqrt u+\sqrt v)^2},
\]
choose \(|I|/H\) approaching \(\sqrt v/(\sqrt u+\sqrt v)\). The maximum over \(t\in(0,1)\) of \((tu)((1-t)v)/(tu+(1-t)v)\) is the displayed right side, by minimizing \(1/(tu)+1/((1-t)v)\). Thus the dense gap is bounded away from zero for all sufficiently large \(H\), with the logarithmic aspect ratio converging inside \((0,2)\). The same proof gives exponentially small relative product excess on **every** large \(H\), not just an even subsequence. If regular \(d_L=d_R=d\), this is \(w<d^{1/4}\). In this range:
\[
 R_F(T_{G,w}^{\otimes H})=e^H(1+O_{G,w}(e^{-\eta H})),
 \qquad
 \widetilde R_F(T_{G,w})=e ,
\]
for every field \(F\), by output flattening lower; the exact circuits are all-ring arithmetically \(O_{G,w}(e^H)\). Geometric border ranks of the powers are squeezed between the same lower and upper. This also extends to non-biregular graphs with degree minima \(d_L,d_R\ge2\), holding that fixed graph's max/min degree ratios constant; rectangle areas then vary, each aspect ratio remains in a compact interval, and aggregate areas still sum to \(e^H\). The C932 uniform-distribution subrank equality uses biregularity and is not asserted for those irregular graphs.

For regular \(G\), the non-strict endpoint \(w=d^{1/4}\) also gives asymptotic rank \(e\): take even \(H\) and apply the equal-sided exact \(N^{2+o(1)}\) work bound at \(\beta=1/2\) of the same primary source, then take \(H\)-th roots. That endpoint has no asserted leading-one or \(O(e^H)\) cost. At \(w>1\) the one-shot Koszul bound of B can still be strictly above \(e\); neither it nor the exact one-shot RR construction is replaced by this argument.

Examples include all affine and projective plane incidence graphs, all regular C4-free graphs, and all graphs of positive minimum degree admitting the condition. Both endpoints in the biregular case are given by this upper and C932's tight-tensor subrank theorem. This is a simple transfer of published dense work, not a new improved dense exponent, not a priority claim on tensor powers, and not a new one-shot C4-free algorithm.

