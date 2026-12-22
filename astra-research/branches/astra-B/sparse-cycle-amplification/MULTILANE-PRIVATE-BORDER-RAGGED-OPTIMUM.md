# Ragged private matching tapes: exact heterogeneous border count

**Corollary of the audited private-border optimum.** For k disjoint
positions with local bilinear-form ranks \(w_i\ge1\), let
\(k_s=\#\{i:w_i\ge s\}\). Then the projected private **border**
count is exactly
\[
             \max_{s:\ k_s>0}\ (k_s+s-1).
\]
Different forms at different positions can be put in standard
dot-product coordinates locally; alternatively take the statement
as prescribed heterogeneous dot products. Crossed corrections are
not priced by this number. Factor A always precedes factor B.
Proof works over every coefficient field. It is not a ragged
unrestricted rank result. It can be less than
\(k+\max_i w_i-1\); e.g. widths 1 and 2 give count 2.

For the lower choose the \(k_s\) wide positions, restrict their
local inputs to s corresponding coordinates, and project every
output onto those positions. Other variables may be set to zero.
The resulting private tape computes the uniform width-s target;
the [all-width flat-span lower](MULTILANE-PRIVATE-BORDER-ALL-WIDTHS-OPTIMUM.md)
there gives \(r\ge k_s+s-1\) for every s. If the original
dot products have arbitrary ranks, the rank-normalizing changes
are per physical position and cannot turn a crossing into a diagonal.

For the upper sort widths ascending and choose increasing integer
degrees \(\delta_i\) greedily by
\(\delta_1=w_1-1,\ \delta_i=\max(w_i-1,\delta_{i-1}+1)\).
Then \(\rho=\delta_k+1=\max_i (w_i+k-i)\), which is precisely
the claimed optimum (among equal-width ties, maximize at the
earliest index). Define
\[
 A(z)=\sum_{i,\ell<w_i} t^{-\delta_i^2-2\delta_i\ell}
               A_{i\ell} z^{\,\delta_i-(w_i-1)+\ell},
 \qquad
 B(z)=\sum_{j,m<w_j} t^{2\delta_j m}
               B_{jm} z^{\,w_j-1-m}.
\]
All z powers here are nonnegative, by the degree lower bounds.
Interpolate the remainder of \(A(z)B(z)\) modulo the monic node
polynomial with \(\rho\) roots \(t^{L+h}\).
Choose \(L>\delta_k^2+2\delta_k(\max_i w_i-1)\) to kill every
wrap in every output \(t^{\delta_a^2}[z^{\delta_a}]\).
An unwrapped term at diagonal i contributes at a only if
\(\delta_a=\delta_i+\ell-m\), making its valuation
\((\delta_a-\delta_i)^2\); the only survivors are a=i and
\(\ell=m\). The ordered crossed monomial correction is as
in the already audited uniform construction. No interpolation
in the t variable or leading-count exact consequence asserted.

Finite control: the attached replay explicitly constructs the
greedy degrees and checks every diagonal address, including
high-address wrap and strict valuation, and the monotone cost
formula on mixed and random width profiles. Uniform actual
node-remainder interpolation was separately checked in the
all-width theorem and is unchanged. No publication.

