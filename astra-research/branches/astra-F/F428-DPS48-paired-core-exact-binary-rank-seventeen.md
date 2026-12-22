# Exact binary rank seventeen for the DPS48 paired core

For the isolated D961 binary residual tensor, ordinary rank over F₂ is **exactly 17**. The lower is F424 and the fixed exact upper is the factor list below. By F425 the same binary tensor has split Laurent border rank at most 16. The integral rational-base lift R also admits a length-16 tape over Z[1/2]: at (-1,-1,-1) the only original Laurent denominator bases are ±1 and −2, with no other denominators in D1069. Thus its ordinary rank is at most 16 over every field of characteristic other than two, and its ordinary rank modulo two is 17. The last statement is over F₂ itself, not over arbitrary characteristic-two extensions.

The scope is the fixed core (32 specially designated rank-one exterior atoms removed from a DPS48 tape), not arbitrary 4×4 matrix multiplication. The 17-core can be added back to these 32 binary exterior atoms for a 49-product whole formula, which is not an improvement over known binary 47. Whether this isolated tensor has border rank exactly 16, and whether an exact 17-core lift over Z exists, remain open here.

## Witness and replay

In the F421/D961 concise coordinate convention, a triple denotes the three eight-bit mode-factor masks, low bit = coordinate zero. The 17 triples are

```
190  35   3
149 240 140
 19  64  11
189 114 131
 55 120  32
 85  53  64
 13 160  14
  3 130  51
 80  84 116
 61 242 176
 14 250  34
 16 183  71
128  81  15
 44 249  17
213   5   4
183 168   1
 84  96 224
```

Discovery used exact binary flips and elementary exact seeds (the same fixed tensor), seed 428, iteration 10,176. The proof of the upper does not rely on reproducibility of the search: `python3 f428-replay/verify_F428_D961_rank17.py` independently expands the 17 dyads over F₂, checks all 512 coordinates against both source projections, derives the three intrinsic physical support maps from ambient D961 data, and rechecks the lifted 17 terms on all 4,096 full coordinates (1,068 nonzero). Each support has binary dimension eight and its projection is invertible, which the verifier checks directly. Raw ambient factors in cyclic mode order and the three mask lists are in `f428-replay/verify_F428_D961_rank17.json` (SHA b4423801c730fa13187dd491f96914d88b62eca29da04ea178e949601a5896cd). This is not the earlier DPS201 rank17; the pinned residual and all entries identify which tensor is meant.
