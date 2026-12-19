# Tensor-power self-activation with an exact parity law

Take `S` to be three independent ordinary seven-by-seven matrix multiplications. Take `T` to be six independent products, of a seven-by-`v` matrix by its own `v`-by-`v` matrix, with widths

    v = 2, 2, 3, 3, 5, 6.

For every positive integer `p`, **`S^⊗p` can border-restrict to `T^⊗p` if and only if `p` is even**. If it can, an exact coordinate construction works over the original field. There is no auxiliary tensor factor: both sides are simply raised to the same power. The result is not about ordinary additive batches or the scalar bilinear rank, and implies no estimate of the matrix-multiplication exponent.

## Why odd powers cannot work

Distributing the tensor powers of these direct sums, the source is `3^p` independent ordinary square products of width `7^p`. The target has one independent slot for every ordered `p`-tuple of original labels, with width the product of those labels' widths and with exactly `7^p` outside rows. The total width of all slots is `(2+2+3+3+5+6)^p=3^p 7^p`. The two outside dimensions are therefore saturated.

By the [saturated transport theorem](TRANSPORT.md), at this budget arbitrary linear maps, even with algebraic limits, require a zero-waste packing of all the slots into `3^p` bins of width `7^p`. Each target slot is indivisible under the theorem because it has the same outside row multiplicity as a source block.

Each bin has width 1 modulo 3 and so needs a slot whose width is not divisible by 3. Exactly three original labels have that property. There are exactly `3^p` such slots and so each bin must receive exactly one. All three original widths are 2 modulo 3, hence each such slot has width `(-1)^p` modulo 3. At odd `p) no bin can be full. This integer argument does not depend on the characteristic of the coefficient field.

In particular the standalone cost of `T` is exactly four seven-by-seven matrix calls, rather than three. An exact four-call packing uses bins `[6], [5,2], [3,3], [2]` with spare coordinates zero.

## Why every even power works

For `p=2`, the 36 ordered slot labels have the following full packing into nine bins of width 49:

| Bin | Slot widths |
|---:|---|
| 1 | 36, 9, 4 |
| 2 | 30, 9, 6, 4 |
| 3 | 30, 9, 6, 4 |
| 4 | 25, 6, 6, 6, 6 |
| 5 | 18, 12, 10, 9 |
| 6 | 18, 15, 10, 6 |
| 7 | 18, 15, 10, 6 |
| 8 | 18, 15, 12, 4 |
| 9 | 15, 12, 12, 10 |

Each listed slot is a distinct product of two original labels, even if its width equals another slot's. For each bin put all its right operands in disjoint diagonal blocks. Put each left input in the corresponding columns and read its matching output columns. The maps are linear and no off-block product contributes. Tensoring these exact maps repeatedly gives every even power.

## Replay

Run `python3 -B tensor_parity.py | cmp - tensor_parity.json` and `shasum -a 256 -c TENSOR-PARITY.sha256`. The replay compares literal trace expansions using both original target labels and both sets of indices, not just the intermediate width multiset. The 36 separate target summands remain independent after multiplying the tensors.
