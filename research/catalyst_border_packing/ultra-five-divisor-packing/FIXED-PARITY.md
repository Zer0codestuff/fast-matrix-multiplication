# One fixed 16×16 primitive, an exact law for every batch size

A job consists of six independent products, each multiplying a 16-by-`v` matrix by its own `v`-by-`v` matrix, for widths

    v = 2, 2, 3, 7, 8, 10.

The two width-2 products may have different right matrices, as do all six. Count ordinary independent 16×16 by 16×16 multiplication tensors, with arbitrary linear pre- and post-processing. For **every** integer `k≥1`, the exact number for `k` independent jobs is

    2k + (k mod 2).

The result allows border restrictions in the lower bound. One job costs 3 calls. Two cost only 4, not 6. At fixed primitive size, the exact savings for independently solving an even number `k` of jobs are `k` whole matrix calls, unbounded as `k` grows. This is a fixed-resource call count, not a scalar bilinear rank, sequential-circuit lower bound, or wall-clock result.

## Proof of optimality

The job widths add to 32. Each outside mode has `16·32=512` independent variables per job, so at least `2k` ordinary 16×16 tensors are necessary. If exactly `2k` calls suffice, both outside modes are saturated. By the [complete transport criterion](TRANSPORT.md), even a border restriction would need a way to place all widths into `2k` bins of size 16 with **zero waste**. Each target has outer multiplicity 16, exactly that of one source, so each target is precisely one indivisible width slot in this criterion. This is a theorem for arbitrary linear maps, not an assumption that all algorithms must be tilings.

Assign weight 2 to width 10, weight 1 to widths 7 and 8, and weight zero to widths 2 and 3. Each width-16 bin has weight at most 2, and each job has total weight 4. Thus a packing into `2k` bins must give weight 2 to **each** bin. Every width-7 slot then needs a width-7 or a width-8 partner. The possible pair 7+8 leaves a gap of one which no available width can fill. Each width-7 slot must therefore have another width-7 partner. There are exactly `k` such slots, so equality requires even `k`. Odd `k` costs at least `2k+1`.

## Exact construction

Two jobs fit into four width-16 bins:

    2+7+7 = 16
    8+8 = 16
    10+3+3 = 16
    10+2+2+2 = 16.

The indicated multiset is precisely two jobs. Put a different generic right matrix in each listed diagonal block, and its left matrix in the corresponding columns. The product gives every required output directly. For a single unpaired job use three bins: `10+3+2`, `8+7`, and `2` (unused coordinates zero). Grouping pairs and applying the odd-job construction proves the formula for all `k`.

In particular this is a purely **additive** activation: two copies together reach the exact dimension lower bound, although neither job can reach that bound by itself. No special tensor catalyst is invoked.

The verifier enumerates all width-16 patterns and all patterns of maximum weight, independently checks the singleton subset obstruction, and compares literal integer trilinear expansions with separately labelled inputs for every `k=1,...,12`. Run `python3 -B fixed_parity.py | cmp - fixed_parity.json` and `shasum -a 256 -c FIXED-PARITY.sha256`. No source of numerical randomness is used.
