# C934 — The \(d^{1/4}\) threshold is sharp for physical rectangles in \(C_4\)-free mask powers

**Scope.** An exact exponent threshold for the wholly on-mask, coordinate-preserving dense-call model in powers of any balanced regular \(C_4\)-free graph; an approximately matching threshold permitting even off-mask rectangles for affine incidence. This is a lower bound for a compiler class, not an unrestricted matrix multiplication or tensor-rank lower bound. It explains which way the C933 dense replacement can and cannot scale.

Use the C908 call model: a call selects sets of physical rows and columns, applies independent lane-linear maps to each selected row/column without mixing physical vertices, and pays the full rank of the resulting **dense format**, not the rank of a special input subspace. Outputs from all calls may be linearly combined; calls may overlap or split lanes. Gates shared internally by different calls are not charged only once in this model. Write \(e,d\) for the seed graph's edge count and balanced degree, and \(W=w^H=d^{\gamma H}\) for the width in the Hth power. Here \(\gamma=\log_d w\) and \(d\ge 2\).

## 1. Dense fixed-format inequality

Use [V. Vassilevska Williams, *The exponents for rectangular matrix multiplication are also tight*](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf), Thm 1 and §4.1: the sharp piecewise expression applies to logarithms of **fixed integer dimensions** by the wire lower bound on rank, not just to asymptotic sequences of rounded rectangular shapes. Let one dense call have dimensions \(A,B,h\) (h contracted), write \(a=\log_d A/H,\ b=\log_d B/H,\ c=\log_d h/H,\ t=a+b\). Its exact rank is at least
\[
 AB\,d^{H K_t(c)},\qquad
                  K_t(c)=\frac{(c-t/4)_+^2}{c}\quad(c>0).
\]
Proof: if \(c\le t/4\), output flattening suffices. For \(t>0,c>t/4\) and all three sides in the curved branch, subtracting \(t\) from the rank exponent gives
\[
 \frac{(c(a+b)-ab)^2}{4abc}=\frac{(c-zt)^2}{4cz},
 \qquad z=\frac{ab}{(a+b)^2}\le\frac14.
\]
It decreases with \(z\) on this interval, so take \(z=1/4\). A zero outer side gives the (stronger) relevant flattening; \(t=0\) gives rank exactly \(h\) and fits \(K_0(c)=c\). In the flat branch with \(c\) the smallest, the defining \(c\le ab/(a+b)\) contradicts \(c>t/4\). In a flat branch with, say, \(b\) smallest, \(b\le ac/(a+c)\) and \(a=t-b\) imply \(c-b\ge(\sqrt{t^2+4c^2}-t)/2\). This dominates \(K_t(c)\), since after scaling \(s=c/t>1/4\) the inequality reduces to \(\sqrt{1+4s^2}\ge 2s+1/(8s)\), true by squaring (indeed \(s^2>1/16>1/32\)). The other flat branch is symmetric. Width one (\(c=0\)) uses \(K_t(0)=0\).

For every fixed \(t\ge0\), \(K_t(c)-c\) is nonincreasing on \(c\ge0\) (linear with slope -1 below \(t/4\), and \(-t/2+t^2/(16c)\) above it). Cap \(h\) at \(h'=\min(h,W)\) by a dense restriction when applying the rank lower bound. Then normalized cost is at least
\[
 \frac{R_{\rm call}}{AB\,h'}\ \ge\ d^{H(K_t(\gamma)-\gamma)}.
\]

For each physical required edge project the computation onto that independent row's and column's variables. A call contributes to this projection only when containing both endpoints, and contributes rank at most \(h'\). Linear mixing of outputs does not change this because exactly one scalar cell can contribute in that call. Rank subadditivity implies \(\sum_i e_i h_i'\ge |E(G^H)| W=e^H W\), where \(e_i\) is the number of required pairs covered by call i. Thus any uniform lower bound on cost per \(e_i h_i'\) converts to an aggregate lower bound, even with arbitrary lane splitting/linear maps.

## 2. On-mask rectangles: exact exponent

In a full on-mask rectangle in \(G^H\), project its two vertex sets to one coordinate. The two projections form a complete bipartite graph in \(G\); each coordinate must therefore have a side of cardinality 1, and its other side has size at most \(d\). Product of the projection cardinalities bounds \(AB\) even if the vertex sets themselves are not products. Hence \(t\le1\) and \(e_i=AB\). Since \(K_t(\gamma)\ge K_1(\gamma)\), the preceding price is at least
\[
               e^H\,d^{H(\gamma-1/4)_+^2/\gamma}.
\]
The lower for \(w=1\) is simply \(e^H\). For even H the C933 opposite-star partition has all outer dimensions \(N=d^{H/2}\), and width \(N^{2\gamma}\); the same published exact dense exponents attain this lower to \(d^{o(H)}\) over all rings in the arithmetic model, including above \(2\gamma=1/2\). Under \(2\gamma<1/2\), the stronger leading-one exact count \(e^H(1+e^{-\Omega(H)})\) follows. An odd H can use an even-power circuit tensor one fixed seed classical formula, so has the same exponential growth (a constant multiplier is allowed for this last inference). Thus the exact threshold of this compiler architecture is \(\gamma=1/4\), with no asserted leading-one at the threshold. This does not preclude globally different methods (e.g. RR/correction gates or linear mixing of physical vertices).

## 3. Affine incidence, allowing off-mask rectangles as well

Let the label field have order \(Q=d\). The real adjacency matrix \(M\) of the incidence graph (rows are nonvertical lines, columns are points) satisfies
\(MM^T=QI+J-D\), where \(D\) is the block matrix of all ones on each of the \(Q\) sibling slope classes; each row and column of \(M\) has sum \(Q\). Thus \((M-J/Q)(M-J/Q)^T=QI-D\). The centered matrix has \(\ell^2\to\ell^2\) norm \(\sqrt Q\) and \(\ell^1\to\ell^\infty\) norm at most 1; Riesz–Thorin gives \(\ell^{3/2}\to\ell^3\) norm at most \(Q^{1/3}\). The constant matrix \(J/Q\) also has \(\ell^{3/2}\to\ell^3\) norm \(Q^{1/3}\). These are estimates on the label graph only; real field interpolation does not constrain the data field.

For \(p\le q\), tensor-product \(\ell^p\to\ell^q\) norms multiply: upper follows by applying one operator at a time and using Minkowski to exchange the middle \(\ell^p,\ell^q\) norms, lower from separated extremizers. Consequently any physical rectangle of sizes \(A,B\) in the affine mask power contains at most
\[
     \min(AB,(2Q^{1/3})^H(AB)^{2/3})
\]
required outputs by Hölder on the indicator vectors. Put \(t_0=1+3\log_Q2\). The additional density price in units \(H\log Q\) is at least \((t-t_0)_+/3\). Summing calls using §1, their price is at least
\[
 Q^{3H}\, Q^{H\min_{t\ge0}\left\{K_t(\gamma)+(t-t_0)_+/3\right\}}.
\]
If \(0<\gamma\le t_0/4\) the latter minimum is zero. For \(t_0/4<\gamma\le 3t_0/4\), it is \((\gamma-t_0/4)^2/\gamma\): on the left of \(t_0\) the term is decreasing, and on the right its first derivative at \(t_0\) is \(-1/6+t_0/(8\gamma)\ge0\), with increasing derivative until \(4\gamma\) and slope \(1/3\) thereafter. For \(\gamma>3t_0/4\) the unrestricted minimum is \(8\gamma/9-t_0/3\), attained at \(t=4\gamma/3\); relaxing the physical upper cap on \(t\) can only weaken the bound.

In particular, on affine tensor powers **even off-mask physical rectangular calls cannot give leading one for** \(w>2^{3/4}Q^{1/4}\). The explicit \(2^{3/4}\) factor is from the centered-plus-constant norm upper bound and is not claimed optimal for a fixed Q. It vanishes in the log-width exponent as \(Q\to\infty\). The result is not the intrinsic upper ceiling on leading widths C918/C921; those different conclusions permit every tensor algorithm and concern wider exponents.

## Reproduction and bounded counterexample checks

The proof uses exact fixed-format lower bounds, then elementary real incidence estimates. The independent small pilot in the companion file checks the curved/flat formula against the inequality for all integer triples bounded by 42 and verifies the exact centered Gram identity for the affine masks over the first small prime fields. No experimental result is used as a proof of an asymptotic rank claim.

