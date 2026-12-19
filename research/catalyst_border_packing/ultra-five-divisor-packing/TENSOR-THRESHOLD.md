# Tensor-power activation can start at any threshold and then never stop

For every integer `m≥2`, there are two explicit direct sums of ordinary matrix product tensors `S,T` such that, at their equal outside dimensions,

    S^⊗p border-restricts to T^⊗p  ⟺  p≥m.

All admissible powers have an exact coordinate construction. This is different from [the prescribed-period construction](TENSOR-PERIOD.md), where powers not divisible by `m` fail forever. Both use the same saturation theorem. The result is not a scalar-product bound.

## A general, exact one-line test for a two-width class

Fix positive integers `r,b,A,s,D` with `D≥2`, `A+Ds=rb). Use `r` source square products of width `b`, and target `A` products of width 1 and `s` products of width `D`, all with `b` outside rows. Let `α=A/r` and `β=Ds/r=b−α`. In the regime `α≥1` and `β≥D²`, there is an exact or border packing at power `p` **if and only if**

    α^p ≥ b^p mod D,

where the right-hand side is the nonnegative integer residue. This assumes arbitrary linear maps, not a priori block maps: the [saturated transport theorem](TRANSPORT.md) makes the whole-slot packing necessary.

To prove the test, use descending divisible-width packing, as in [the period proof](TENSOR-PERIOD.md). The target has `binom(p,j) A^(p−j)s^j` slots of width `D^j`. After placing all widths at least `D^j`, their total could fill at most all remaining whole `D^j` slots, requiring that the total contribution of smaller widths per bin is at least `b^p mod D^j`. This is also sufficient: greedy placing each width works if the bound is met at each `j`, because all larger widths are multiples of it and do not change binned residues. For `j=1` smaller-width mass per bin is `α^p`. For `2≤j≤p` the width-`D^(j−1)` contribution alone is `binom(p,j−1) α^(p−j+1) β^(j−1)≥D^(2j−2)≥D^j`. Every higher test thus passes automatically.

## Explicit threshold parameters

Set

    D=2^m−1,      b=D²+2,      r=mD(D+1),
    A=2r−D,       s=rD+1.

Then `A+Ds=rb` and `α=2−1/(m(D+1))`, `β≥D²`. For `1≤p<m`, `b^p mod D=2^p`, greater than `α^p`, so no border packing exists. For `p≥m`, the elementary inequality

    α^m ≥ 2^m − m·[1/(m(D+1))]·2^(m−1) = D + 1/2

shows `α^p>D−1`, hence all such powers are exact. Here `α>1`. This closes the lower and upper sides for every power.

At threshold 2 this gives source width 11 and 24 independent calls; the 45 width-one and 73 width-three target products (each with 11 rows) do not fit at the base power but do fit at **every** power starting from 2, including power 3. Multiplying all dimensions of all base summands by a common `g≥2` replaces 1 and 3 by `g` and `3g` without changing the criterion after cancelling the common scale.

Replay `python3 -B tensor_threshold.py | cmp - tensor_threshold.json` and `shasum -a 256 -c TENSOR-THRESHOLD.sha256`. The program runs exact descending placement on grouped equal capacities for 1,258 power instances across thresholds 2 to 35, and independently tests the residue formula over additional small feasible parameter profiles. The proof covers all integers; the replay uses no floating point.
