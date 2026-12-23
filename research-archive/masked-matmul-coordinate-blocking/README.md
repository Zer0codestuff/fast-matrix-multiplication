# When coordinate blocking is strictly suboptimal for masked matrix multiplication

This research manuscript compares two ways to compute the same selected entries of a matrix product. It gives the optimal asymptotic cost of literal coordinate dense-call covers, even with arbitrary row, column and inner-index sets, overlaps, and extra outputs. It then constructs a family in which an exact algebraic row mixer and output map beat every such cover.

The coordinate-cover formula uses the known Gray–Wyner type-graph profile of Yu, Anantharam and Chen. The contribution is its reduction to a matched dense-call benchmark and the strict same-operator separation. The existential separation and uniform division-free integer construction do not require a recent exact dense exponent. The explicit `d=4`, `k=2` illustration is conditional on the separate recent exact exponent inputs identified in [the paper](PAPER.md); it is not an ordinary-rank claim. No dense exponent improvement, hardware measurement, or absolute priority claim is made.

## Reproduction

Run with Python 3 and no additional packages:

```sh
python3 -B verify_mask.py
python3 -B verify_integer.py
```

These check exact polynomial coefficients, conditional type rectangles and translate coverage, and Laurent-series interpolation used in the integer construction. The general theorems are proved in the paper. `SHA256SUMS` pins the paper and replay sources.
