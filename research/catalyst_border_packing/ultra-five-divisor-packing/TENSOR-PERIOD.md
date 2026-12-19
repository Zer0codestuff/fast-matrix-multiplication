# Any prescribed tensor-power period at the exact dimension budget

For every integer `m≥2), explicit direct sums of ordinary matrix products `S_m,T_m` have the following property, over every field:

    S_m^⊗p border-restricts to T_m^⊗p  ⟺  m divides p.

Whenever conversion is possible it has an exact coordinate construction. This is **tensor-power self-activation**, not addition of separate jobs and not catalysis by an auxiliary factor. It answers every positive power at the specified saturated resource budget. It does not settle unrestricted or asymptotic scalar tensor rank.

## Construction of the base pair

Put `L=2^m−1`, `b=2(L+1)=2^(m+1)`. The source is `L` independent square products of width `b`. The target consists of independent rectangular products:

- `L` products `MM(b,1,1));
- `b−1` products `MM(b,L,L)`.

All products have the same number of outside rows `b). The target widths sum to `Lb`, so both outside variable dimensions are saturated. To avoid any width-one target, multiply **all** three dimensions of every source and target by the same integer `g≥2`. At tensor power `p), every target width and source bin capacity is multiplied by `g^p), and every outside row multiplicity equals `(gb)^p`. The integral transport condition is identical after dividing the widths by `g^p).

## No power except multiples of m

At power `p), the source has `L^p` bins of size `b^p` and the target has

    N_j = binom(p,j) L^(p−j) (b−1)^j  distinct slots of width L^j,

for `j=0,…,p`. The exact and border [transport theorem](TRANSPORT.md) turns saturation into zero-waste packing of the whole slots.

A bin must contain an item not divisible by `L`, since `gcd(b,L)=1`. There are exactly `L^p` such items, all of width 1. Thus every bin receives exactly one and its capacity has remainder 1 modulo `L`. But `b≡2 mod L` and 2 has exact multiplicative order `m` modulo `2^m−1`: `2^m≡1`, whereas for `0<j<m`, `1<2^j<L`. Hence `m|p` is necessary.

## Exact packing at m

We use a simple fact about items whose widths are powers of `L`. Put `B=b^m` and `R=L^m`, the capacity and the number of bins. Pack in decreasing order of width. When considering width `d=L^j`, all already used widths are multiples of `d`, so every remaining bin has the same remainder `B mod d`. The total number of available whole `d`-slots is the total residual capacity minus `R(B mod d)`, divided by `d`. As a result, descending greedy packing succeeds if the total width of all smaller items is at least `R(B mod d)` for every `j`. Indeed at each step this condition leaves enough whole slots, regardless of earlier assignments; the total width equality then ensures no waste when the final width-one items are packed.

At `p=m`, dividing the total widths of the smaller items by `R` gives the integer

    sum_(h<j) binom(m,h) (b−1)^h.

Since `b^m=(L+1)^(m+1)`, its residue modulo `L^j` is at most `sum_(h<j) binom(m+1,h) L^h`. Term by term the first sum dominates this truncated binomial:
`b−1=2L+1≥2L`, and `2^h binom(m,h)≥binom(m+1,h)` for `0≤h<m`. For the latter, use `2^h≥h+1≥(m+1)/(m+1−h)`. Thus every greedy test passes. Put a distinct right operand in each resulting diagonal slot and select its corresponding outside blocks. Tensoring this exact map gives every multiple of `m).

For example, period 3 has base primitive width 16 and seven source calls. The target has seven width-one and fifteen width-seven products with 16 rows. At the third power, all 10,648 ordered target slots fill 343 ordinary width-4,096 calls. No first or second power reaches the saturated budget. Scaling the base by `g=2` turns these base target widths into 2 and 14 while preserving exactly the same activation period.

## Replay

Run `python3 -B tensor_period.py | cmp - tensor_period.json` and `shasum -a 256 -c TENSOR-PERIOD.sha256`. The program packs exact integer counts for periods 2 to 60, separately constructs individually labeled target slots at periods two and three, and compares literal ordered coefficients of the complete period-two tensor squares. It depends only on the standard library.
