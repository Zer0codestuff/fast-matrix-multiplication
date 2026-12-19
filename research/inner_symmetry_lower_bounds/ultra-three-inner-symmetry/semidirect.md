# An elementary semidirect-product packing, with no stabilizer roots

The positive construction in [prime-powers.md](prime-powers.md) admits a
simpler original-coordinate implementation. No diagonalization of the
multiplicative stabilizers is needed. It saves one logarithmic factor in
the general base-field upper bound. For truncated rings over F2 the
entire change of basis is rational with coefficients 0,1,−1 and a
single power-of-two normalization.

Let G=A⋊H where A is finite abelian; H acts on A by automorphisms. Use
left translation on the |A||H| group elements as the shared-index
permutation action. For each orbit O of H on the additive characters
of A pick χ∈O and representatives t∈H/H_χ. With the convention
(h·χ)(b)=χ(h^{-1}b), put

    f_(h,t)(a,b) = [a=h t^{-1}] (h·χ)(b),       h∈H,

where (a,b) labels the physical group element with a∈H,b∈A. For fixed
a the possible h are exactly a t as t varies, and the characters
(a t)·χ run through O once. Across all O this basis is just a block
permutation of |H| ordinary additive Fourier matrices. Its inverse
uses reciprocal characters and the single factor 1/|A|. Under left
translation (c,d), (a,b)↦(ca,d+cb). The translated coefficient column
has h replaced by ch and scalar (ch·χ)(−d), independent of t.

Write the matrix product in this hidden basis. For every O and h, run
the same ordinary MM(m,|O|,p) algorithm on the t coordinates. Left
translation permutes h, fixes t, and the two scalar factors cancel.
Thus the actual weighted term tensors are permuted, with cost

    |H| · Σ_O R(m,|O|,p).                                              (1)

Here the field must contain the additive character values and have
|A| invertible. No assumption that |H| is invertible is needed for
this construction. For truncated A=F_ℓ[t]/t^k additive, all scalar
multipliers lie in μ_ℓ, independent of k. The trace descent described
in [field-dichotomy.md](field-dichotomy.md) then costs at most ℓ products
per multiplication over any base field of characteristic different
from ℓ, using base-field formulas for each |O|. For ℓ=2 the ±1
coefficients already lie in the base field; there is no descent overhead.
With c identical coordinate-block copies, replace each R(m,|O|,p) in
(1) by R(m,c|O|,p). In particular the prime-power upper bound improves
to O_ℓ(log n · sqrt(n)) R_K(m,ceil(sqrt(n)),p), with the corresponding
inner width increased by c for repeated identical blocks.

## Exactness for abelian-by-abelian groups, even with modular quotient

Over an algebraically closed K with char(K) not dividing |A|, if H
is abelian, (1) is the exact minimum for this fixed regular action,
even assuming only stable first-input spans per output direction.
This includes the case in which char(K) divides |H|.

To prove this, decompose every first-input span at fixed output by
A-character using its idempotents, possible since |A| is invertible.
For each χ the coordinate module of the regular G-representation
has dimension |H|, realized by functions of a at fixed χ. It carries
d=|H:H_χ| regular copies of the stabilizer J=H_χ: J acts freely on
the H-index a by left translation. The target restricted to that
character and its dual is MM(m,|H|,p). The corresponding first-input
spans are stable under J. We claim that their total dimension is at
least |J|R(m,d,p).

Indeed J is abelian. Write J=P×D, with P its Sylow subgroup for the
coefficient characteristic and D of invertible order (take P trivial
in characteristic zero). Splitting the regular D-action by characters
gives |D| independent sectors, each carrying d copies of the regular
P-module. For a stable span S in such a sector, its dimension is at
least |P| times the dimension of its projection to the coefficient
sums on the d regular copies in every outer row. Choose independent
pivot coordinates of that projection; the map to the corresponding
P-modules is surjective modulo the augmentation ideal, hence surjective
by nilpotence. This is the proof of [modular-transitivity.md](modular-transitivity.md)
applied with d copies. The target on these residue coordinates and matching
dual directions is MM(m,d,p). Summing over |D| sectors proves the claim.
Finally sum over the d distinct χ in orbit O to get d|J|R(m,d,p)=
|H|R(m,d,p), and then over O. For a splitting field not algebraically
closed the upper uses its own ordinary ranks and extension gives a lower
bound in terms of the algebraically closed ranks.

## Explicit 4×32 by 32×4 witness

Let A=F2[t]/t³ additive, H=1+tA, |G|=32. The additive-character orbit
sizes are 1,4,2,1. Over Q use 16,49,28,16 products respectively (ordinary
coordinate multiplication, twice-recursed Strassen, four Strassen tiles,
ordinary coordinate multiplication). Each block repeats |H|=4 times:
**436 products**. In characteristic two any transitive regular or
nonregular action on these same 32 shared coordinates needs **512**.
The 436 formula has inputs and outputs with coefficients 0,±1 and common
denominator eight. This example does not improve the unrestricted
format rank.

`python3 -B truncated32_test.py` builds the factors, verifies all 262,144
integer tensor coefficients after clearing 8, and checks exact permutation
of the positive/negative weighted term tensors for all 32 regular actions.
The deterministic `--factors` output uses sparse signed index-value pairs.
