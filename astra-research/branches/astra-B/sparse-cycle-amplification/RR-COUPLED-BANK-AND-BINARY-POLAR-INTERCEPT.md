# Coupled type/offset charging raises the polynomial incidence width

**Theorem (analytic; audit requested).** Fix \(p=2\) or \(3\).
For every sufficiently large label order \(Q=p^m\) (all m),
the affine-incidence masked product \(y=ax+b\) of width
\(1\le w\le Q^\alpha\) has an exact signed-ternary circuit over
any associative unital data ring using \(Q^3+O(Q^{3-\eta})\)
ordered data products, with a fixed \(\eta>0\). One may take
\(\alpha=1/550\) for p=2 and \(\alpha=1/1500\) for p=3.
These are refinements of the prime-label exponents, not of
data characteristic or dense multiplication. The data ring never
carries out label-field or interpolation arithmetic.

Use RR-REFINED-TOWER-BINARY-TERNARY-AFFINE-MASK.md for the degree-p
tower refinements and inverse-fibre evaluation data. In particular
the allowed coset size will be \(k=p^d\) with an even d, chosen
below. No minimum distance is needed anymore. The novelty of this
note is to **charge by a single relative label** jointly in type
and offset, rather than multiply a global type union and global
offset union. In characteristic two a quadratic intercept with
polarization further reduces the set of offsets for each label.

## 1. Conditional bank price for a fixed relative label

In a coset of a projected-type fibre, write the physical matching
\(a_i=a_0+s v_i,\ x_i=x_0+s^{-1}v_i\) as in C910,
with \(v_i\) enumerating V. The RR constraints and inverse-fibre
directions do not depend on the choice of finite code C other than
requiring its lift into \(L(B)\). For a crossing with
\(\lambda=v_j-v_i\ne0\), let \(c_\lambda\in F_p^n\) be its unique
codeword. At each of the \(\mathrm{wt}(c_\lambda)\) positions where
it is nonzero, the type \(T(a_i,x_j)\) has a specific zero block:
the single block for binary, the block at role \(\eta=c_{\lambda,i}\)
for ternary. Uniform types in the quotient have independent uniform
residues, of size \(s_0=16\) or 729 respectively. Thus for this
particular label the number of eligible types is exactly
\[
                            |M|s_0^{-\mathrm{wt}(c_\lambda)}.
\]
This need not be the same type subset for different labels.
For each eligible type and each offset, the physical pair count is
\(Q^3/|M|\). If \(B_\lambda\) bounds the number of possible offsets
for this one relative label, a bank upper estimate is therefore
\[
   Q^3w^2\sum_{\lambda\ne0}B_\lambda\,s_0^{-\mathrm{wt}(c_\lambda)}.
\]
Bank entries are still the literal ordered lane monomials;
any multiplicity in this estimate is harmless overbilling.
No value of the target-type decoder affects those bank factors.
The private cost remains \(Q^3(1+(w-1)/\sqrt{k})\).

For p=3 the old symmetric intercept already gives the one offset
\(\lambda^2/2\) for each λ, i.e. \(B_\lambda=1\). This differs
from the older k/2 price that charged every offset for every
eligible type. In particular no on-mask zero offset is needed in
this odd-label variant.

## 2. A polarization identity for smaller binary offset sets

In binary label fields choose any ordered basis \(e_1,\ldots,e_d\)
of V over F2. For \(v=\sum_j v_j e_j\) set
\[
                       g(v)=\sum_{j<k} v_j v_k e_j e_k.
\]
Its polarization is
\(g(u+\lambda)+g(u)+g(\lambda)
   =u\lambda+\sum_j u_j\lambda_j e_j^2\).
Use the intercept
\[
                   b_i=\beta-sx_0v_i+g(v_i),\qquad y_i=a_i x_i+b_i.
\]
Here \(v_i\) in the intercept is the whole field label.
The constant addition \(g(v_i)\) preserves the bijection from β
to the intercept of each fixed quotient pair; nothing in the
coverage or type condition changes. The offset of a crossing
with \(u=v_i,\lambda=v_j-v_i\), directly in field characteristic
two, is now
\[
 \lambda(u+\lambda)+g(u+\lambda)+g(u)
    =\lambda^2+g(\lambda)+\sum_j u_j\lambda_j e_j^2.
\]
Consequently \(B_\lambda\le2^{\mathrm{wt}(z)}\) for the d-bit
basis index z of λ, instead of k. Squaring is F2-linear and
injective, so for a nonzero index each free sign/support in this
last formula is harmless to the upper bound. An offset may still
be zero; as in C910 a within-matching cross use is not a diagonal
even if that physical pair is a target somewhere else. This is
a label-only identity over the characteristic-two label field,
not a division by two in the data ring.

## 3. Binary systematic weighted enumerator

Use a binary systematic generator for C with first d code
coordinates equal to z, and \(n-d\) binary parity coordinates
\(h(z)\). This is possible since the refined tower supplies n
places and d<n. The basis \(e_j\) is the lift of the jth code
generator row. For each nonzero z, the weight
\(w_\lambda=\mathrm{wt}(c_\lambda)\) is
\(\mathrm{wt}(z)+\mathrm{wt}(h(z))\), so the total coupled
enumerator is
\[
  \sum_{z\ne0}(2/16)^{\mathrm{wt}(z)}16^{-\mathrm{wt}(h(z))}.
\]
For uniform linear h each nonzero z has uniform h(z). The
expectation is exactly
\(((1+2/16)^d-1)(17/32)^{n-d}\).
Expose the parity columns one at a time and choose a value
minimizing their conditional expected enumerator (there are 2^d
choices per coordinate). The initial identity block ensures
injectivity with no extra condition. This choice is deterministic
and independent of the input matrices.

In the refined tower, \(n=\lfloor.7g\rfloor\) and \(g>4m/315\).
Take d the largest even integer ≤.43n. For \(w\le\sqrt k\)
the relative bank price is at most
\[
      2^d(9/8)^d(17/32)^{n-d}
       =2^{-(\tau-.43(1+\log_2(9/8)+\tau))n+O(1)},\quad
       \tau=\log_2(32/17)>0.9125.
\]
The coefficient \(\tau-.43(1+\log_2(9/8)+\tau)\) is positive
(\(>0.017\)); this is a fixed negative power of Q. Also
\(d/2\ge .215n-O(1) > (.602/315)m-O(1)
=.0019111\ldots\,m-O(1)\). Hence
\(w\le Q^{1/550}\) is eventually below \(\sqrt k\) and
the private excess decays by a fixed power of Q.

## 4. Ternary one-offset enumerator

In the refined tower use as before the two degree-six roles for
every code coordinate and \(\eta=1,-1\). For a fixed λ at
each nonzero code position one known role vanishes, and
\(s_0=729\). A uniform linear ternary generator on d symbols
over n coordinates gives the expected **unweighted** enumerator
\[
    \sum_{z\ne0}729^{-\mathrm{wt}(c_z)}
          \quad\text{expectation}\quad
        (3^d-1)\left({1+2/729\over3}\right)^n .
\]
Choose its value no larger than this by the same columnwise
conditional expectations. In this variant no initial systematic
columns are needed: the final expectation bound is <1 and
any nonzero kernel word alone would contribute 1.
For d largest even integer ≤.49n and \(w^2\le k=3^d\), the
relative bank price is at most
\[
             3^{2d}\left({1+2/729\over3}\right)^n
                    \le 3^{-(.02-\log_3(1+2/729))n},
\]
again a fixed negative power. The refined tower gives
\(n=2g>2m/676\), so \(d/2>.49m/676-O(1)
=.00072485\ldots\,m-O(1)\). The width \(w\le Q^{1/1500}\)
is eventually below \(\sqrt k\) with strict power slack.
The zero-pole/direction laws and output partition here are
unchanged relative to the inverse-fibre theorem.

These improvements rely on using a *single* real physical
crossing and its one relative label in the ledger. Multiplying
a union of all eligible types by a union of all offsets would
not prove these rates.

## Exact binary polar replay

Run PYTHONDONTWRITEBYTECODE=1 python3 replay_rr_binary_polar_bank.py.
Over a binary label field of order 256 it verifies all 240
nonzero relative index/position polarization identities;
each conditional offset count is *exactly* \(2^{\mathrm{wt}(z)}\)
in this fixture because the squared basis is independent.
It checks 15,360 actual physical crossing conditions and 1,024
signed ordered \(M_2(\mathbb Z)\) outputs, with a nontrivial
four-block projected type. It also exhausts 256 systematic
parity choices and recovers the predicted weighted expectation
\(1419857/67108864\). This checks the delta, not the existence
of every large evaluation fibre (proven separately).
