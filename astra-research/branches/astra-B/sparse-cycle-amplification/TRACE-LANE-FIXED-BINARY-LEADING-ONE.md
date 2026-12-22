# Trace lanes give leading one in fixed characteristic two

**Theorem.** For every fixed \(0<\alpha<\frac12\log_2(4/3)\)
and all integers \(1\le w\le N^\alpha\), ordinary dense
\((N\times w)(w\times N)\) has an explicit exact binary-coefficient
bilinear circuit with \(N^2+O_\alpha(N^{2-\eta})\) ordered data
products, for some \(\eta>0\). The binary coefficient identities
hold over every associative unital ring of **characteristic two**.
No evaluation in an extension is required for the data, no scalar
division occurs, and all factors/decoders are binary. The standard
output flattening lower over fields is N². No conclusion in
characteristic zero, for odd characteristic, for dense square
exponent, or for total arithmetic/runtime.

This closes the gap between the audited C899 rich characteristic-two
leading-one theorem and the separate fixed-binary packing descent
(which by itself gave only quadratic order and lost the leading
constant). The extension field below is a temporary label
coefficient factory, not the data ring. After computing traces,
every gate has only integer coefficients 0 or 1.

## 1. Choice of exponents and the sparse translation space

Fix \(\beta<1\). Choose an odd integer \(R\ge3\) with
\(\beta<1-1/R\). Let \(a\) be odd and tend to infinity, put
\(\ell=Ra\), \(q=2^\ell\), \(Q=2^a\), and \(s=Q-1\).
Then \(s\mid q-1\). Among residues \(0,\ldots,q-2\), the subgroup
of multiples of s has \((q-1)/s\) elements, is stable under doubling
modulo q-1, and its doubling-orbit sizes divide \(\ell\).
There are at least \((q-1)/(s\ell)\) orbits. This is
\(\Omega(q^{1-1/R}/\log q)>q^\beta\) for all sufficiently large q.
Pick one exponent \(a_p\) from a distinct orbit for each lane
p (the zero orbit is allowed). In particular all later orbit/parity
arguments concern these actual representatives, not the larger
number of multiples before quotienting by doubling.

Let \(D\) be the union of binary digit-downsets of every nonzero
multiple of s in \(1,\ldots,q-2\), plus 0. Put
\(V=\operatorname{span}_{\mathbb F_q}\{(t^e)_{t\in\mathbb F_q}:e\in D\}\).
The evaluation rank is at most \(|D|\); additive translation
preserves V by the binary digit polynomial identity. One has
\(|D|=O_R(q^{1-\delta})\) for some \(\delta>0\). Here is a proof
that bounds the union for **all** nonzero multiples, not just
a short interval of positive lane differences.

For any such exponent z, \(e=q-1-z\) is another nonzero multiple.
Regard e as R blocks of a bits in base Q. Their sum is
\(j_0(Q-1)\) with \(1\le j_0<R\), because the sum is positive,
is congruent to e modulo Q−1, and attaining R(Q−1) would require
e=q−1. The low a bits of the sum are \(Q-j_0=(Q-1)-(j_0-1)\);
every bit with index at least \(\lceil\log_2 R\rceil\) is 1.
During addition the incoming carry is at most R−1. No block
window of \(T=\lceil\log_2(R+1)\rceil\) consecutive high columns
can have zero bits in all R limbs: its output all-ones sequence
would force the incoming carry's T low bits all one and its
value at least \(2^T-1>R-1\). Now z is the bitwise complement
of e. Every downset element of z obeys the same forbidden
all-ones pattern on each such T-column window. Take disjoint
windows; the union of all permitted downset vectors has size
bounded by
\[
  q(1-2^{-RT})^{\left\lfloor
         (a-\lceil\log_2 R\rceil)/T\right\rfloor}
     =q^{1-\Omega_R(1)} .
\]
This handles every exponent that will arise, including negative
or independently doubled lane exponents. The constant exponent 0
is also included. There is no assumption that the actual binary
evaluation rank reaches this upper bound.

## 2. Transfer the private tape coefficients to F₂

Matched positions are labeled by a subset of the entire \(\mathbb F_q\).
For a target i and evaluation point t, use at lane p A-coefficient
\(\operatorname{Tr}_{q/2}((t-i)^{a_p})\) and B-coefficient
\(\operatorname{Tr}_{q/2}((t-i)^{-a_p})\) when \(t\ne i\).
At \(t=i\) both are zero, **including for the exponent-zero lane**.
The gate multiplies the binary linear combination of all its A
inputs by the binary linear combination of its B inputs, in order.

For equal desired position i and arbitrary lanes p,r, its coefficient
vector g at t is the ordinary product of these two trace values,
binary-valued. For \(t\ne i\) expand the traces in the auxiliary
field. The exponents in the expansion are
\(2^j a_p-2^k a_r\bmod(q-1)\), \(0\le j,k<\ell\).
They remain multiples of s because \(s\mid q-1\).
Every nonzero term gives a translated monomial in V; that
polynomial is also zero at the pole \(t=i\). The zero exponent
contributes the binary vector \(1-{\bf1}_{t=i}\), not 1, because
the private coefficient is forced zero at the pole.

For p≠r there are **no zero exponent pairs** by distinct orbit
choice. For p=r let the actual orbit size be h, any divisor of
\(\ell\), not necessarily \(\ell\) (including h=1). The number of
zero exponent pairs is \(\ell\cdot(\ell/h)=\ell^2/h\), odd because
both \(\ell\) and h are odd. Thus the exact binary vector g
satisfies:
- for p≠r, \(g∈V\);
- for p=r, \(g-(1-{\bf1}_{t=i})∈V\).

There are two equivalent ways to get binary helper routing. The
cleaner implementation uses the binary space \(B\) spanned by
1 and by all the **binary** vectors just stated to lie in V,
for all i and lane pairs, including the equal-lane residuals.
It is translation invariant because generators for all i are
present. Its dimension over F₂ equals the Fq rank of its binary
generator matrix and is at most \(\dim_{\mathbb F_q}V\le |D|\).
This must include the equal-lane residuals; using only cross-lane
vectors is not sufficient in general. With dimension b0=o(q),
C899's transitive evaluation matroid argument gives two disjoint
binary helper bases \(S_0,S_1\) of size b0 once \(2b0\le q\).
Indeed translate any basis, average intersections to obtain
rank(A)≥b0|A|/q, and invoke Edmonds' two-base packing criterion.
Interpolate in B on those helper coordinates using binary
Gaussian elimination. Alternatively start from V over Fq and
apply Tr to **each routing coefficient** after verifying the
ordered coefficient identity: every private gate coefficient
is already binary, so trace commutes with the coefficient sum,
and \(\mathrm{Tr}(1)=1\) since ℓ is odd. This is not extracting
or tracing a data value. The binary-space implementation is
both simpler for finite fixtures and avoids that conversion.

Use C899's two evaluation tapes of the same field:
- genuine targets \(\mathbb F_q\setminus S_0\), helper \(S_0\),
  all q evaluation gates;
- genuine targets \(S_0\), helper \(S_1\), gate points
  \(S_0\cup S_1\) only.
A routing subtracts the B-interpolant on its helper set and
then reads its targets. It annihilates each described residual
and the constant. Equal-lane matched coefficients are therefore
the target delta, since the minus sign equals plus in F₂.
The private gate count is \(q+2b0=q+O(q^{1-\delta})\), with all
q genuine positions covered and no change of exponent list.

## 3. Bank identity is independent of binary routing weights

Retain the C899 outer binary code C and additive isomorphism
\(\iota:C\to(\mathbb F_q,+)\). For a good desired difference t,
an injective coset match has physical pairs
\((x,y)=(a_0+t\mathbin{\&}c_i,\ a_0+t\mathbin{\&}c_j+t)\)
with target labels \(i=\iota(c_i), j=\iota(c_j)\).
For a crossing let \(c=c_i+c_j\ne0\) and \(u=t_{\rm eval}-i\).
The B point difference is \(t_{\rm eval}-j=u+\iota(c)\).
Thus the **actual two binary input forms** of this crossing are
\[
 \sum_p\operatorname{Tr}(u^{a_p})A_{x,p},\qquad
 \sum_r\operatorname{Tr}((u+\iota(c))^{-a_r})B_{y,r}
\]
with each pole factor zero separately. They depend only on
(x,y,c,u), not on t, a0, choice of helper tape or any coefficient
used to route this product to an output. Those routing weights
may differ from one use to another, but do not change the
local binary factors either with direct F₂ elimination or
with traced auxiliary routing. This is an equality of raw input
forms before routing or cancellation, not a claim that two
different weighted contributions must coincide.

Since \(x+y=t+t\mathbin{\&}c\) is zero on support c, for a
fixed nonzero c the available (x,y) coordinates number
\(N_0^2 2^{-\mathrm{wt}(c)}\). At most q values of u per such
key give the C899 bank bound \(qN_0^2\Psi(C)\). Bad t are
computed classically, also ≤\(qN_0^2\Psi(C)\) because \(w≤q\).
Their outputs are disjoint from all good outputs. An individual
decoder coefficient is just a binary sum of possibly repeated
contributions and remains 0 or 1; neither its value nor
simplification changes the bank count.

## 4. Width and sizes

For the uniform α in the theorem choose
\(\alpha<\tau<\gamma<c_0/2\), \(c_0=\log_2(4/3)\), then choose
\(\beta<1\) with \(\tau<\beta\gamma\) and an odd R as above.
For binary outer grid \(N_0=2^L\), choose code dimension \(\ell\)
as the largest odd multiple of R ≤γL, hence
\(\ell=\gamma L-O_R(1)\). C893's exact conditional-expectation
enumerator construction works for any prescribed dimension
with this strict rate slack; its even-dimension choice served
a different private tape and is not required here.
Then \(q=2^\ell\), all \(w≤N_0^\tau\) are ≤q^β eventually,
and the two relative excess terms are
\(O(N_0^{-\gamma\delta}+N_0^{2\gamma-c_0})\), both powers
negative. Width 1 is ordinary outer product. For general
integer N choose fixed \(\alpha/\tau<\kappa<1\) and the largest
dyadic \(N_0≤N^\kappa\); pad outer blocks only, leaving width
unchanged. Write \(\theta=\min(\gamma\delta,c_0-2\gamma)>0\).
The number of outer block pairs is \(\lceil N/N_0
ceil^2\),
for cost at most \((N+N_0)^2(1+O_\alpha(N_0^{-\theta}))\).
Hence one may take
\(\eta=\min(1-\kappa,\kappa\theta)>0\).
All constants depend on the fixed α and ensuing fixed parameters,
not on N, w, or the data ring.

**Prior-art correction.** [Uznański, 16 December 2026](https://github.com/izulin/thinmatmul), Theorem 1.1, already states a stronger dense result for every fixed thin-width exponent below 1/2, with both a leading-one product count and quadratic total operations over arbitrary rings. This local dense construction is an alternative, not a global improvement. Lee is only a comparison to that specific older theorem.

## Replay and matched scope

Run:
    PYTHONDONTWRITEBYTECODE=1 python3 replay_trace_lane_fixed_binary.py

The primary fixture independently builds the actual binary
translated-residual code and both helper bases at q512/ℓ9
with all nine distinct orbits of multiples of 7 as lanes.
It exhausts matched diagonal lane coordinates and verifies
physical bank reuse by independent literal factor reconstruction.
This is not evidence that the full polynomial-width theorem
is already advantageous at q512; the sparse-overhead estimate
is analytic.

Literature comparison: [Lee v2](https://arxiv.org/html/2612.07975v2)
proves quadratic-order bilinear rank, all fields, for polynomial
thin width exponents <0.172… with a width-dependent constant.
[Brockett–Dobkin](https://doi.org/10.1137/0205041) uses division
by two for its own leading-one subpolynomial-width result.
This note wins both exponent range and leading coefficient in
the narrower **characteristic-two** domain; no broad literature
priority claim is made before independent audit.
