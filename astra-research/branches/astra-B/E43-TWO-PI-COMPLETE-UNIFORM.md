# E43: coincident π pivots on the A leg, alone or with E42 on B

## Scope and proof

Take `3∈S₀⊂{3,…,d−2}` of size k and d≥5. One may use no second cut, or `3∈S₁⊆S₀` of size ℓ as in E42. In the clean A gauge (Γ anchor 1,2), all upper-only physical row shifts preserve prior A-only zeros. If the second cut is present, they also preserve the new other-axis zeros: those are expressed in opposite-colour sums and unchanged diagonal ell/u. With the cut-end x coordinate L=d−1, write the physical A correction in row h using the real raw entries `P_hi` of its upper shift; `P_hi=u_i+u_L` for i<L, `P_hL=u_L`. The A `X` increments in the real 2×2 colour positions are `P,−P,−P,P`; Γ does not move. Define `Pbar_hi=P_hi−P_hh`.

For each h∈S₀ and each i not in S₀ the A π form (slots 4 and 11) in **either** directed edge (i,h) or (h,i) has derivative `−Pbar_hi`. This is the same raw π expression derived in E42: for incoming (i,h) use `δX₂(h,i)=−P_hi`, `δX₃(h,h)=P_hh`; for outgoing (h,i) use `δX₁(h,i)=−P_hi`, `δX₀(h,h)=P_hh`. Thus choose the incoming edge for i≠0 and the outgoing edge (h,0) for i=0, to avoid the old E35 removal of incoming slot4 at i=0. Existing E35 masks, A shear and C shear masks, and second-axis dependent A zeros do not hit either of the chosen slots. In particular with one selected endpoint C removes slots1/6 on incoming edges, not 4/11. Neither chosen tag can intersect the selected-only cubic moves (edge slots 2/7 and pure selected triples). E42 on B uses other edge slots, 3/10, and remains disjoint. Both statements concern algebraic masks, not measured runtimes.

Replace each old one-drop off-diagonal A cube towards an unselected i by the two-drop π equation. If `q` denotes its original form before the new A physical fill, the exact triangular solve is:

```
P_hh = q(cube(0,h,D),bar0),
Pbar_hi = q(pi(i,h))  for i unselected, i!=0,
Pbar_h0 = q(pi(h,0)),
Pbar_hj = -q(cube(0,h,j),bar0) - Pbar_j0  for h!=j both selected,
Pbar_hh = 0.
u_i = Pbar_hi - Pbar_hL (i<L),  u_L = P_hh + Pbar_hL.
```

The derivative of the selected-to-selected cube is the oriented sum `Pbar_hj+Pbar_j0`; the synthetic cube derivative is `−P_hh`. These are the same unchanged equations in `multi_ghost` of E38. Thus the given rows uniquely solve arbitrary right sides, and no new dense solve is needed: the compiler uses O(kd) additions, with exact equivalence checked against physical coefficient elimination. As when using the E42 B fill, tensor correctness follows from varying only the unobserved output row representatives under the existing dual maps. This does not claim that it is possible to vary the conjugate column embeddings independently.

There are k(d−k) swaps, each saves a product, but the prior A `t0` dependent zeros from the weighted cube sum can all be reactivated. Charge all k; the guaranteed net gain is **k(d−k−1)**. Other vanishing products are not needed for this proof. For the double-axis topography, combine gain with E42's independent ℓ(d−k−1), for a **(k+ℓ)(d−k−1)** reduction relative to the exact clean E38+E40/E41 baseline in `E42-PI-COMPLETE-UNIFORM.md`. For the single-axis topography subtract k(d−k−1) directly from E38 clean, with ℓ=0. Both cubic moves still work since the single-leg physical pivot choices do not touch their identity support and these identities allow arbitrary colors in the globally filled companion factor, as described in E38/E41.

## Exact materialization

Single: `E37_odd_deleted_row_fill.py 33 3,4,5 --uniform --cubic --off-anchor-gamma --fast-cubic --fast-fill --pi-A=incoming --archive`.
Double: `compile_E39_AB_double.py ../astra-E/<E40-complete-certificate> --clean --fast --pi --pi-A=incoming --archive` (add `--cubic --second-cubic` where applicable).

| Shape | Prior product count | E43 products | E43 linear gates | Digest of decompressed archive |
| --- | ---: | ---: | ---: | --- |
| 31×31×33 | 14,544 | 14,530 | 118,165 | `4197aaaed46a0042357aad948f57b4f1837b9d04a4a8098151a7f3ac10d0c675` |
| 29×29×33 | 14,122 | 14,086 | 114,497 | `c5d328166cb92c60bbedebec70ca259eb91ef2dd9234bc9cd60879ee229ba7eb` |
| 29×32×33 | 14,439 | 14,403 | 116,640 | `66dbbaf0d2166284f0f300f18ee5d63e2193a8a35388100b7bb94516ed4e7b38` |
| 20×32×33 | 12,849 | 12,813 | 104,940 | `8113355ba41d07d5f40bc7a29892bdc3fbec5fd0f9668cc4b78d47bdab5ba015` |

All rows satisfy exact dense rational trials from the staged compiler. See neighboring exact `*.verify.log` files for independent Brent coefficient equality audits and noncommuting 2×2 block trials as they are recorded. Straight-line arithmetic counts charge one for nonunit scaling and one for binary addition/subtraction, with signs and reuse free. Real execution time not claimed.

## Expanded cap128 rank closure

`compare_E42_pi_closure.py 128 --two-leg` adds only E43 bounds (one-axis and double-axis) to the pinned D expanded reference plus E35 strong, clean E38, clean E40/E41 and E42. Of 357,760 ordered-by-size shapes, **21,351 improve**, including 138 witnessed natively, with aggregate 2,499,015 saved products; example 107×119×124: 580,080→578,496. Proxy exponent stays 2.7583139824. Full results `E43-TWO-PI-CLOSURE-128.json`. This baseline is the local named closure, not a literature-global envelope. No publication.
