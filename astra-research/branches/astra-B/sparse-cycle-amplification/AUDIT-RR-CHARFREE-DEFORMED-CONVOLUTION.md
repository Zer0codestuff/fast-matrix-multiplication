# Independent audit of C's characteristic-free matrix convolution

**PASS**, for the arithmetic model of unit-cost fixed integer scaling,
rectangular circuit already inside the strict dense width region,
and fixed p. This covers data modules over the integers and thus
noncommutative rings, mixed characteristic, and \(\mathbb Z\) with
no p inverse. It concerns a fixed-matrix-by-varying-data convolution
as in the [binary](RR-BINARY-WIDTH2-CHART-COMPILER.md),
[ternary](RR-WIDTH2-LINEAR-COMPILER.md), and
[larger odd prime](RR-ODD-ALL-PRIMES-WIDTH2-COMPILER.md)
width-two compilers, not cryptographic or finite-modulus recovery.
The data arithmetic is exact on the same operator.

## 1. Monic remainders and localization audit

Fix a prime p, r additive group axes, and \(L=(2p-2)r+1\)
(which can be replaced by 1 when r=0). Set
\(d\) minimal with \(p^d-1\ge L\).
Use the central free integral coefficient algebra
\[
 A=\mathbb Z[\zeta,u]/(\Phi_p(\zeta),\,f(u))
\]
where \(f\) is a monic degree-d integer lift of an irreducible
mod p. The reduction of A mod p is
\(\mathbb F_{p^d}[\zeta]/((\zeta-1)^{p-1})\), local even if
nonreduced. An element with nonzero residue at \(\zeta=1\)
is a unit there: write it as its nonzero constant residue
times \(1+\text{nilpotent}\), invert by a finite geometric sum.
Its integer multiplication matrix on the free basis has
determinant coprime p, so its inverse over
\(\mathbb Z_{(p)}\otimes A\) has every basis coefficient of
denominator coprime p by Cramer's rule. This only uses a
finite free unital commutative algebra, not that A is an
integral domain or a maximal order.

Take L lifts \(\epsilon_j\) with distinct nonzero field
residues. For root choices \(\alpha_i(\epsilon)=\zeta^i+i\epsilon\),
\(0\le i<p\), the difference at an evaluation node has nonzero
residue \((i-i')\bar\epsilon\) for distinct root indices and
is therefore invertible in this localization. Differences of
evaluation nodes are equally invertible. This accounts for
*all* denominators in both Lagrange inversions; no separate
untracked inverse of p appears.

In the deformed polynomial \(P_\epsilon(x)=
\prod_i(x-\alpha_i(\epsilon))\), the coefficient of \(x^j\)
has degree in epsilon at most \(p-j\). Reduction using
\(x^p=-\sum_{j<p}P_j(\epsilon)x^j\) cannot increase total
degree in \(x,\epsilon\). A product of two basis monomials in
one axis has total degree at most \(2p-2\). Across r axes the
epsilon degree of every remainder coefficient is at most
\((2p-2)r\), and multiplying by arbitrary fixed/varying input
entries and summing bank orbits does not affect that degree.
So L points interpolate the exact remainder and at epsilon
zero the operator is precisely convolution in
\(\prod_i(x_i^p-1)\) (no canonical lift or approximant).

## 2. Concrete denominator clearance and work

At every chosen epsilon-node, the forward separable root
evaluation maps are integral in the basis of A from the
beginning. At each frequency the fixed kernel matrix multiplies
a varying bank matrix via the same universal integral thin
circuit; its variable inputs remain linear in the already paid
bank. It suffices to precompute only two positive integers:

1. \(B_0\) the lcm of all rational basis denominators in
   the **one-dimensional** inverse root matrices across every
   epsilon node.
2. \(B_1\) the lcm of the basis denominators of the scalar
   Lagrange weights for evaluating the remainder at epsilon=0.

Replace each inverse root map by \(B_0\) times itself and the
outer interpolation weights by \(B_1\) times themselves.
Because each term undergoes exactly r inverse axis maps and
one outer interpolation, the result is uniformly \(B=B_0^rB_1\)
times the desired convolution, with \(p\nmid B\).
All resulting constants are literal integer matrices in the
extension basis. Project onto its constant-coordinate copy of
the data module only after these computations. No division in
the data ring, extra varying scalar product, or hidden
data-dependent coefficient growth assumption is needed.

Separately, use the unnormalized p-point DFT with root \(\zeta\)
and inverse-character sums **without the divisions**. The tensor
identity gives \(p^r\) times the same convolution over A, hence
over the original module after constant-coordinate projection.
This follows directly from \(\sum_{i=0}^{p-1}\zeta^{ai}=0\)
for nonzero a mod p. Fixed Bézout weights for B and \(p^r\)
combine the two answers and are legitimate integer linear maps
on any abelian data module. Both outputs are over the *same*
literal bank values, computed once, not products in two
algebras. This clearance construction is somewhat simpler to
account for than a new denominator on every wire.

The integral extension rank is \(O_p(1+\log(r+1))\).
A fixed scalar operation in this extension is implementable
by its precomputed integer multiplication matrix with at most
the square of that rank overhead; general products of
extension elements are not required here. There are \(O_p(r+1)\)
epsilon nodes, separable transforms with \(O_p(r+1)\) axis stages,
and \(p^r\) frequency slots at each node. A strict thin
matrix certificate supplies \(O(XY)\) fixed-by-varying scalar
work per slot, and \(XR+RY=O(XY)\) for its input arrays.
Thus the total is
\[
 O_p\bigl(XY\,p^r (r+1)^2 (1+\log(r+1))^2\bigr)
\]
for the fixed-by-varying linear convolution, without charging
setup, integer bit-length scalings, or bounded-word time.
The binary base-class split has \(\sum_{\rm class}XYp^r=Q^3\)
and the odd case has \(XYp^r=Q^3\), so the application preserves
both their asserted product a priori prices and near-output
scalar complexity.

## 3. Replay and priority qualifiers

Run `python3 audit_rr_characteristic_free_deformed_convolution.py`.
This independent replay builds fixed root/interpolation matrices
with exact rational coefficients, clears the two denominators
**before** executing the bank-data circuit, and separately
compares both scaled branches and the final Bezout result
against direct convolution with an independently ordered
\(2\times2\) integer matrix product per supplied bank entry.
Cases p=2, r=3 and p=5, r=1 over integers, and p=7, r=1 over
\(M_2(\mathbb Z/14)\) (reduce every tensor-axis stage and the
outer sum) check 160 scalar outputs. The mixed characteristic
case deliberately has p and another prime noninvertible. The scales
in these fixtures have 39, 948 and 5,118 bits, respectively:
unit-cost fixed scalings should not be misread as hardware
or bit complexity.

The use of complementary denominators/Bézout is classical:
[Cantor–Kaltofen, *On Fast Multiplication of Polynomials Over
Arbitrary Algebras*](https://users.cs.duke.edu/~elk27/bibliography/91/CaKa91.pdf)
applies a related principle to univariate multiplication.
Their multivariate Kronecker transfer incurs padding on a
many-small-axis grid; it does not directly give this charged
result on the elementary-abelian grid with large fixed
rectangular matrix batches. [Bernstein, multicyclic convolution
§4.12](https://link.springer.com/article/10.1007/s40993-022-00402-0)
has relevant generic transforms under root/inversion hypotheses
and separate bounded-bit modular reductions; §4.12.2 discusses
why naive segmentation in many fixed-small axes is an issue.
Neither comparison is a comprehensive priority check on group
convolution. The audited substantive claim here is the
exact arbitrary-ring transfer into the width-two masked
matrix circuit; no independent priority for the generic
convolution method is inferred.
