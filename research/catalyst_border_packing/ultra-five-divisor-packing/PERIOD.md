# Prescribe the first batch size that reaches the matrix-call lower bound

For **every integer `m≥2`** there is a fixed ordinary square primitive `MM(b,b,b)` and a fixed job `J_m` made only of independent ordinary matrix products, such that for **all** batch sizes `k≥1` its exact cost is

    cost_b(k copies of J_m) = 2k + 1 if m does not divide k,
                           = 2k     if m divides k.

No catalyst or border limit is used by the constructions. The lower bound excludes even border restrictions under arbitrary linear maps. The first batch size that reaches the unavoidable `2k` outside-dimension bound is exactly the prescribed `m`; larger eligible sizes are precisely its multiples. One job costs 3 calls, while `m` jobs use precisely `2m` of the same primitive. The size of the primitive depends on the chosen period but is fixed for all batches in its family. This is a fixed-matrix-call theorem, not a scalar tensor-rank or time-complexity result.

## Explicit widths

Put

    c=m(m+1),      x=c+1,      b=m(x+1)=m(m²+m+2),      L=b−c.

Every target product has `b` rows, and its right operand is an independent square matrix. One job contains:

| Width | Number of products |
|---|---:|
| x | 1 |
| x+1 | m−1 |
| L | 1 |
| m | m |
| m+1 | 1 |

All widths sum to `2b`. Thus each outside variable space has `2b²` coordinates per job. At the exact dimension lower bound of `2k` calls, the [transport theorem](TRANSPORT.md) makes a full width-`b` packing necessary and sufficient, even allowing border maps. The reason whole widths cannot be fractionally assigned at equality is that all target and source outer multiplicities are the same `b`.

## Why divisibility is necessary

Give widths `x,x+1` weight 1 each, width `L` weight `m`, and the two small widths weight zero. Each job has weight `2m`. Each bin of width `b` has weight at most `m`: an `L` cannot fit a second `L` or any heavy `x` (since `x>c`), and `(m+1)x>b`. A full packing into `2k` bins must give weight exactly `m` to each.

A bin that contains any width `x` therefore has exactly `m` heavy widths chosen from `x,x+1`. If `h` of them are `x`, its unfilled width is `h`. No small item has width below `m`. So a zero-waste bin containing `x` must have `h=m`, never an intermediate count. There are exactly `k` width-`x` items. Consequently `m|k` is necessary.

## Why this is the only obstruction at every batch size

For a group of `m` jobs, fill `2m` bins as follows.

1. One bin takes all `m` heavy width-`x` items and one small width-`m` item.
2. Use `m−1` bins, each holding `m` items of width `x+1`.
3. Place each large `L` item in its own bin. Fill one of these bins with `m` items of width `m+1`, and each of the other `m−1` bins with `m+1` items of width `m`. Both complements equal `c=m(m+1)`. The available number of width-`m` items after step 1 is exactly `m²−1=(m−1)(m+1)`.

Every bin is full. For `r<m` leftover jobs, assign each its own almost-full heavy bin (`m` heavy items of total width `b−1`) and a second bin containing `L` and all its small items except one of width `m`. This second bin fits, since all its small items would exceed its complement `c` by one. The `r` omitted width-`m` items together occupy at most one more bin. Thus nonzero remainder costs exactly one extra primitive.

At `m=2` this gives [the 16×16 parity example](FIXED-PARITY.md); at `m=3` it gives primitive width 42 and eight target widths `13,14,14,30,3,3,3,4`. One and two jobs cost 3 and 5 calls; three jobs hit the lower bound of 6; four jobs cost 9.

Replay: `python3 -B period.py | cmp - period.json`; `shasum -a 256 -c PERIOD.sha256`. The standard-library program independently enumerates every full-width pattern for periods 2 to 6, verifies individually labelled bin schedules up to period 30, and compares literal integer coefficient expansions against their target for small cases.
