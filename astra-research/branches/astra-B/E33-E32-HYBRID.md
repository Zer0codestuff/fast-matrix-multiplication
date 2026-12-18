# Nonlocal E33 trace with shared E32 edge rebates

Let `m=d-6` be the number of ordinary vertices. For `m=0 mod 4`, `m>=52`, the E32 tensor of shape `(2d-6,2d,2d-1)` admits the rational bilinear upper bound

```
2m³ + 116m² + 442m + 1025.
```

This is a full matrix-multiplication rank bound, not a bound for the isolated bulk; it is not an asymptotic-exponent improvement or an unqualified record claim.

## Exact substitution

1. E32 has rank `R_LITA(2d)-60d-7` with the B60 oblique completion and E's last four Q(m) pair-kernel pivots. It contains `16*binom(m,3)` untouched *indices* for triangles on three distinct ordinary vertices. The values of the factors are in the refined gauge, not generally the older E20 values.
2. In each phase p, the three-ordinary triangle forms are the usual raw `Y` forms with the refined `+,-,-,+` shift by the appropriate pivot divided by three. The completion is the same linear substitution in all terms of a leg. Thus the raw trace-plus-rebate identity from E33 applies to the actual refined forms.
3. For each arc `(u,v)` and repeated adjacent factor pair, still in the refined gauge, the old edge table and the six rebate pair directions obey `R1 = E_i - R0` and `R4 = - E_j - R3`. These are formal identities starting with eight independently assigned raw colours and leaving its independently shifted `t0`, `t3`, `g_pi`, and diagonal controls free. The first repeated adjacent pair selects old edge slots `(8,0)`, the next `(7,2)`, and the third `(6,1)`. Reverse orientation uses the same identities with slots 12 higher when the packets are combined. The pair identities can all be applied together: every affected **old term index** occurs in one and only one phase, and every changed rebate remains in its own phase. The code/certificate `audit_E33_rebate_pair_absorption.py` / `E33-REBATE-EDGE-PAIR-ABSORPTION.json` independently finds 4 shared directions on the two orientations in each pair; its local-rank warning does not affect the simultaneous implementation, whose disjoint supports are checked by `audit_E33_E32_hybrid_closure.py`.
4. Only `12m(m-1)` rebate products remain; the existing edge products change only in their previously unused (third) factors. The exact fixed-size trilinear replay in `compile_E33_E32_hybrid_arithmetic.py` uses rational values for all the independent raw colours and controls.
5. The fused trace uses the colour-signed tensor product of the rational rank-48 `M4` decomposition and an uncut even LITA square `M_{m/2}`. There are at least `2n-2` mutually disjoint diagonal-only terms per phase at inner side `n=m/2` (symbolic certificate `E33-INNER-DIAGONAL-QM-CERTIFICATE.json`, 15,204 coefficient checks). Each triggers a masked-leg `4×4` scheme with 28 products: split into the four relevant `2×2` multiplications, each has rank 7. The trace therefore costs at most `48*R_LITA(n)-120n+120 = 2m³+36m²+76m+312`.
6. Rank total: `R_LITA(2d)-60d-7 − 16*binom(m,3) + trace + 12m(m−1)` with `d=m+6`.

## Concrete ledger

At `m=96`, shape sorted `(198,203,204)`: old native E32 2,949,769; new 2,881,985; difference 67,784. The isolated arithmetic component consisting of the pure bulk **and** its ordinary-arc terms has 2,395,520 products and 15,610,303 linears before, and 2,327,736 products and 15,128,689 linears with the hybrid. This counts additions/subtractions plus nontrivial constant multiplications in the live tapes (transposed using the same scalar linear-gate model as prior ledgers); actual embedding of the controls into the full tensor is not priced here. Three exact Q tests sizes 3, 4, 5, four dense trials each, check the edge integration against the pinned bulk and naive fused trace. See `E33-E32-HYBRID-ARITHMETIC-m96.json`. No wall-clock claim.
