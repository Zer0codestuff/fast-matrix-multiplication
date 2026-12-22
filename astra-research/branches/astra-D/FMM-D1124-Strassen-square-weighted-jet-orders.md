# Weighted jet obstruction: delayed mixing delays cyclic spectral change

The D1112 moving-normal proof has a weighted form. For any formal exact
Strassen-square arc (over any field), remove exact reciprocal and physical
gauges if useful. Suppose a conditional product benchmark y approximates
the factor tuple x modulo t^ℓ, with outer column gauge changes of order
≥p and inner row gauge changes of order ≥q, where p,q,ℓ≥1. Then each
individual composed characteristic polynomial is constant modulo
`t^(2 min(p+q,ℓ))`. The bound is for this literal matched benchmark;
it does not say every arc can be approximated arbitrarily closely.

**Proof.** Follow the two gauges for the measured slot (s,u) as in D1112.
At a different row and a different column, the signed normal defect
on the transformed slot derivative is a product of an O(t^p) and an
O(t^q) normal evaluation, because each unperturbed functional vanishes
on that one-digit slot. If either label agrees it is exactly zero.
Hence $d\phi_y-N(t)J_y=O(t^{p+q})$. This remains true for the
characteristic-polynomial derivative, using the same fixed spectral
polynomial multiplier of the trace derivative at the benchmark.
The total exact benchmark error is the sum of products of two isolated
whole-atom changes. An outer change ΔO has order ≥p; its degree <2p
coefficients are linear in formal vertex-gauge changes and are annihilated
by the respective static trace normal. More directly, expand an exact
near-identity gauge in the elementary factor action: the linear
part of its deviation (all coefficients, regardless of orders) is
an isolated physical infinitesimal gauge, while nonlinear terms
have order ≥2p. Multiplication by the moving outer normal, differing
from the static one first in order ≥p, leaves O(t^(2p)). Similarly
the inner paired value is O(t^(2q)). Thus $N(t)E(t)=O(t^{2p+2q})$.
The actual factor discrepancy h=x−y is O(t^ℓ). Its trace variation equals
$d\phi_y h+O(t^{2ℓ})$, while the Brent difference equals
$J_y h+O(t^{2ℓ})$. Substitute the moving normal and the error pairing:
the three remainders have orders 2p+2q, p+q+ℓ, and 2ℓ, whose minimum
is exactly 2 min(p+q,ℓ). The characteristic-polynomial gradient uses the
same scalar multiplier as in D1112, so the result includes all coefficients.

## Two useful uniform consequences

1. **One-sided contact.** Suppose, after physical/reciprocal gauge,
   x agrees with an exact one-sided conditional trajectory through order
   k−1, for k≥2. The difference at degree k lies in the base Brent
   tangent, since both trajectories are exact. D795 splits it into a
   physical/reciprocal part and the two conditional parts. Remove the
   physical/reciprocal degree-k part by exact gauge curves starting
   at order k, and absorb the two conditional parts by adding one-digit
   changes of order k into the benchmark. This gives (p,q,ℓ)=(1,k,k+1)
   up to swapping digits. Each composed polynomial is constant through
   degree 2k+1. In particular every arc with a purely one-sided first
   derivative preserves all these coefficients through degree **five**,
   whether or not its second derivative remains one-sided.
2. **Ramified arcs.** Suppose x is the constant base tuple modulo t^k,
   after removing any exact physical/reciprocal motion. Exactness implies
   that each coefficient at orders k,…,2k−1 independently lies in the
   base Brent tangent: products of two discrepancies start in degree
   2k. Split each of those coefficients using D795 and absorb them
   in physical/reciprocal changes and conditional changes, all starting
   at order k. Nonlinear interactions again cannot affect orders
   below 2k. This constructs a benchmark with (p,q,ℓ)=(k,k,2k),
   proving individual cyclic characteristic polynomials constant
   modulo **t^(4k)**. This is a valuation/contact statement and not
   the weaker observation that a previously analyzed arc can be
   reparameterized.

No assumption is made that every exact arc stays on a demonstrated
component. In a genuinely mixed unramified direction this still only
guarantees degree three; degree four there remains open.
