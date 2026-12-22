# Connected sharp masked-work separations all the way to arbitrarily slow degree growth

**Internal candidate.** For sufficiently large binary label degree m
and any integer scale s→∞ (with **no upper bound**), put
Q=2^m, u=min(s,m). There is a connected, Q-regular, simple
bipartite mask on N=2^(m+s) vertices per side with E=QN outputs.
For 1≤w≤2^(2·10^-9 u) an exact circuit over every associative
unital data ring uses
\[
             O(E)\ \text{scalar operations},\qquad
             E+O(E2^{-10^{-9}u})\ \text{paired data products}.
\]
In the coordinate-preserving physical dense-call model the
separately paid dense-format rank is \(\Omega(E\max\{1,wu/m\})\).
Thus for s≥c m with any positive fixed c, its sharp price is
\(\Theta(Ew)\), while the exact arithmetic stays strictly O(E).
For each fixed density exponent σ∈(1,2), the choice
s=floor((2−σ)m/(σ−1)) gives \(E=\Theta(N^\sigma)\) and
polynomially growing width. With s≫m, the degree can grow as
slowly relative to N as desired, while w remains polynomial in Q
and unbounded. The mask is connected and regular, not inflated
with isolated inputs. No arbitrary-mask, intrinsic rank,
dense-square exponent, bit complexity, or setup bound.

This replaces the high-dimensional additive-intercept limit of
RR-SUNIT-ARTIFICIAL-INTERCEPT-VOLTAGE-ALL-DENSITIES.md by arbitrary
sheet permutations. The bilinear result remains an algebraic
variant, not an assumption of this theorem. The key is that the
sheet permutation may be chosen at the **pair of slope/abscissa
cosets**, not at every physical base edge. It then never changes a
tile linear coefficient, even if it is one full cycle of
unbounded order.

## 1. Two covers with exactly repeated computing tiles

Use the binary two-projection S-unit spaces A,X,C in K=F_(2^m)
as before, with \(AX\subset C\), and genus
\(u/F\le g\le2.1u/F,\ F=3\cdot10^7\). Write
\(q=d_A+d_X+d_C\le2371g\). Set \(\ell=\lfloor g/4\rfloor\),
\(D=2^\ell\), \(b=s-d_C-\ell\), and take an arbitrary sheet set
\(\Gamma\) of size \(2^b\). No field or vector space structure
of this dimension is needed. Let \(P_C:K\to C\) fix C and
write i(a),j(x) for the cosets modulo A,X. At each pair of
cosets choose a permutation \(\tau_{i,j}\) of Γ.

The untagged mask on physical vertices (a,β,γ), (x,υ,η) is
\[
       \upsilon=\beta+P_C(ax),\qquad
       \eta=\tau_{i(a),j(x)}(\gamma).
\]
Dropping sheets gives the same simple quotient incidence mask
as in the periodic cover theorem. On every quotient edge choose
an independent uniform permutation of [D], and impose it on the
physical tag copies above that edge. The final graph is a Γ-cover
of the quotient D-cover, and a D-cover of the untagged graph.
Every row has one neighbor per x, and every column one per a.
The two side sizes are \(QD|C||\Gamma|=2^{m+s}\). This holds for
arbitrary τ, not only the connected choice below.

For representatives a0,x0 and a=a0+α, x=x0+ξ, embed a local
tile of (unshifted C) intercepts β,υ with
\[
     \beta_{\rm phys}=\beta+P_C(\alpha x_0),\qquad
     \upsilon_{\rm phys}=\upsilon+P_C(a_0x_0+a_0\xi),
     \qquad(\gamma,\eta)=(\gamma,\tau_{i,j}(\gamma)).
\]
The remaining edge equation is exactly \(\upsilon=\beta+\alpha\xi\)
because \(\alpha\xi\in C\). A physical edge determines its
macro coset pair and its unique left sheet γ. As γ varies,
the quotient permutation for every local base edge is unchanged.
The right sheet relabels which physical raw-variable addresses
are wired, not a row coefficient. Thus the original exact lifted
signed tape and the D² bank work on exactly repeated local
matrices, partitioning all physical outputs.

## 2. Connectedness and the sharp restricted comparator

Use identity \(\tau\)'s except at one pair (i*,j*), where τ is
a single \(2^b\)-cycle on Γ. Its support pair will be chosen
outside six macro pairs used below. First, at any fixed slope
a, a 4-walk through slopes a,a' in the **same** A-coset and
abscissae x,x' has identity sheet holonomy (both τ's cancel)
and C-shift \(P_C((a+a')(x+x'))\). Fix any nonzero
a+a'∈A; varying x+x' reaches any desired C-shift. Hence each
C intercept is attainable at a given sheet without changing it.
At a slope outside i*, traverse a 4-walk via a slope in i*,
one abscissa in j*, and one outside j*. It uses the special
permutation exactly once, possibly inverted. The C-shift can
be corrected by the former 4-walk. Iterating reaches all Γ sheets.
Every slope/abscissa then follows by a lifted base path from
this reachable fiber, so the untagged graph is connected.

To impose connectedness of the D tags, fix \(z\notin\{0,1\}\)
and take slope sequence \(0,1,1+z^{-1}\) and abscissae \(0,1,z\).
The closed walk \(0,1,1,z,1+z^{-1},0,0\), read alternating
slope and abscissa, has C voltage
\(P_C(1+z^{-1}z)=0\). Its six (a,x) pairs are distinct. Choose
the special coset pair in neither the designated slope cosets
nor designated abscissa cosets (there are many available),
so this actual cycle has identity Γ holonomy. Its quotient
permutation keys are distinct by (a,x). Its D holonomy is a
uniform random permutation, a single D-cycle with probability
1/D. That connects the final tagged cover by path lifting.
The quotient rectangle failure probability (C937 moment proof
as checked in the periodic cover) is <4 N_q^(-14)<1/D.
Therefore a connected assignment achieves the envelope
\[
 e_q(A_0,B_0)\le
   [A_0 B_0/w+8(A_0+B_0)\log N_q]/\log(1+D/w),\quad
 N_q=2DQ|C|.
\]
Layer cake over physical representatives in any rectangle
preserves the envelope exactly under an arbitrary Γ-cover.
This transfer does not require the special connected choice
of τ's. Charging the lane capacity h' and using the dense
flattenings gives the \(\Omega(Ew\,u/m)\) price exactly as in
the earlier theorem: log N_q=O(m) and log(1+D/w)=Ω(u).
Output flattening adds Ω(E). Constant-density deletions can
be included; they can spoil the asserted connectedness.

## 3. Strict arithmetic for very large sheet sets

Run the same lifted local tape with the full D² crossing bank
and the same separate shared decoder. Now split every macro
pair's \(2^b\) permuted holder tiles into equal batches of
\(2^{b_0}\) columns, where \(b_0=u-d_C-\ell\le b\).
The outside exponent per bank decode is
\(q+\ell+b_0=d_A+d_X+u\ge u\), with both normalized aspects
in fixed positive intervals on the scale u. The previous
cutoff loss <.394g against bank deficit >.626g is unchanged.
The separate shared decoder still has the much smaller row
exponent d and >.098g deficit. The two fixed pregate transforms
have larger gaps. This gives O of each batch's output count
by the same primary thin integral work theorem, **uniformly**
even if s/u tends to infinity. Taking one giant batch and
extrapolating the compact-aspect theorem would not be justified.
Each physical edge contributes one private paired product,
with shared and bank counts bounded as in the previous note.
Hence the total bounds in the statement follow.

The new statement is a compiler/model separation for a wide
range of regular connected masks. It reuses the prime-degree-
independent S-unit geometry, signed tape and quotient random
rectangle proof; it does not imply a better asymptotic exponent
for any dense square product or for arbitrary selected entries.
