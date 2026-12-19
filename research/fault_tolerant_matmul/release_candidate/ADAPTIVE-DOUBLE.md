# Two bad products with an adaptive third check

The exact 313-product 7×7 by 7×9 algorithm corrects **two arbitrary failed bilinear products in 327 clean / 337 worst-case products** over characteristic-zero fields and the field with 2⁶¹−1 elements. This improves the separate fixed-list bound of 341 by choosing the third check after the first two syndromes, and by repeating at most three individual main products. A Python run deliberately forces both recovery branches to use all 337 products. Nothing here lowers the ordinary rank or claims optimality in the adaptive model.

## Prefix and candidate generation

Assign the 283 signed output directions and the two check-only directions the two-component signatures in rational.json. All 40,470 pair determinants are nonzero over both fields. Two initial checks therefore detect every nonzero output correction involving no more than two bad products. A zero syndrome finishes at 327. If the syndrome is nonzero, solve the two linear equations for each possible pair of directions. This gives at most 40,470 candidate explanations, including single-direction ones with zero for the other coefficient. At most one one-direction explanation is compatible. Multiple explanations can prescribe exactly the same output correction, which does not matter.

Choose the next rank-one probe to assign different values to different candidate *output* corrections. Use the left weights λ^i and the right weights λ^(7k). For any pair of distinct output corrections, the difference between their third observations is a nonzero polynomial in λ with degree at most 62; its coefficients are precisely the 63 output-coordinate differences. At most 50,771,193,330 values are excluded by all pairs. Thus a suitable λ exists over any characteristic-zero field or over the stated 61-bit prime field. The finite reference tries λ=2,3,… and confirms every collision is a genuinely identical output correction. The same existence argument works for entries from any algebra over these fields: a nonzero vector polynomial of degree ≤62 has at most 62 scalar roots, by an invertible Vandermonde system.

## Resolving an apparently bad third observation

The adaptive check costs seven products. If there was no possible one-direction explanation from the prefix, two faults must already have occurred, so the adaptive observation is trustworthy. If there was a unique one-direction explanation T, and the third observation either agrees with T or matches no explanation, correct according to T. Otherwise the only possibilities are T, with a faulty third check, or the different output correction D identified by a correct third check. In either case both faults have now occurred, so any additional products are reliable.

- If T is a main direction, recompute its one, two or three physical products. No two-direction explanation with a different output can use T, because two prefix columns are independent. If a recomputation finds an actual discrepancy, T was the error; otherwise use D.
- If T is an auxiliary direction, rerun some main products whose signed output directions meet each compatible support for D. If any differs, use D; if all agree, use T. A purely auxiliary D has the same output as T and was already handled. Independent exact rational and 61-bit finite-field scans prove the required support cover costs at most three physical products. The scan considers both unit-axis syndromes; every nonzero scalar multiple has identical support sets and gap structure, including for block errors over the field.

Thus the clean cost is 313+14, and the worst case is 313+14+7+3. This includes faults in any check product. It requires exact arithmetic, including trusted linear arithmetic and candidate comparisons; 40,470 candidate solves are not a claim of runtime acceleration.

## Replay

    python3 -B verify_adaptive_double.py
    python3 -B adaptive_double.py
    python3 -B adaptive_double_online.py

The rational checker uses exact normalized integer numerators and denominators, not finite-field equality. Both scans found 39,772 and 39,774 distinct nonzero candidate corrections for the two auxiliary-axis cases, respectively; only two cases per axis require all three repeats. End-to-end tests include nonadaptive two-fault cases and two intentionally forged third observations that reach the worst-case count. The optional scan writes adaptive-double-cover.json; the runtime only needs the original signed factors and rational.json.
