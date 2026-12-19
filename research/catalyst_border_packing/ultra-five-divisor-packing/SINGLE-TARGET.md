# One surplus coordinate buys no extra target rows

Fix a single source multiplication `MM(a,b,b)` and a target width `v≥2`. Let `U` be the largest integer `u` for which it can produce `MM(u,v,v)` by a border restriction (linear pre- and post-processing, limits allowed). Take `b≥v`.

- If `v|b`, then `U = a b/v`.
- If `v∤b`, then

      a floor(b/v) ≤ U ≤ floor(a(b−1)/v).

  In particular, if `b=qv+1` then **`U=aq`**, for every positive `a,q`. The achievable value needs no limit. More generally the same equality holds whenever `0 < r=b mod v` and `a(r−1)<v`.

For example **one** `MM(120,9,9)` can compute `MM(240,4,4)` but cannot even border-compute `MM(241,4,4)`. Source/target variable dimensions alone permit up to 270 rows. For every `n≥3`, one `MM(n,n,n)` cannot compute `MM(n+1,n−1,n−1)`, even approximately in the algebraic degeneration sense; `n` rows do fit. This is an exact resource-conversion statement, not a rank lower bound for the target algorithm.

The main example in the [divisor note](README.md) also has a stronger, single-product form: `MM(6,6,6)` cannot border-produce `MM(8,4,4)`, **even though the same four-by-four right operand is used for all eight rows**. If the two independent four-by-four products fit, identifying their right operands and stacking their outside modes would yield that forbidden single product.

## Proof

Concision on the two outside variable spaces gives `uv≤ab`. To attain `u=a floor(b/v)`, partition the first `v floor(b/v)` entries in both width axes into equal groups of size `v`. Put the target middle operand on every diagonal block and zero elsewhere. Reshape each outside operand so its target row index is `h a+i`, where `h` labels the block and `i` runs through the source row index. Extra source coordinates are zero. Every target trace monomial occurs once. Any smaller row count follows by cropping.

If `uv>a(b−1)`, the [divisor theorem](README.md) requires a homogeneous degree-`b` form whose positive power divides `det(X)^u` for the target's generic `v × v` matrix. Unique factorization forces `v|b`. Thus in the nondivisible case `uv≤a(b−1)`, giving the upper bound. When `b=qv+1` the two integer bounds coincide. ∎

Run `python3 -B single_target.py | cmp - single_target.json`. The verifier checks 800 one-surplus width cases, directly expands small positive transforms into ordered trace monomials, and tests both the general remainder condition and the square-source adjacent-size corollary. No external algebra package is needed.
