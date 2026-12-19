# Nine independent four-by-four products versus eight with a tensor catalyst

Let `P(a,b)=MM(a,b,b)` and

    T = P(16,3) ⊕ P(40,2).

Computing these two independent products by a linear restriction of independent four-by-four multiplication tensors costs **exactly nine MM(4,4,4) calls**, even if border restrictions are permitted when testing whether eight suffice. Yet for the ordinary square-product catalyst

    C = MM(2,2,2) ⊕ MM(4,4,4)

there is an **exact** restriction

    (8 independent MM(4,4,4)) ⊗ C   →   T ⊗ C.

Neither constituent of the catalyst on its own helps. In fact no collection of equal-width square packets helps, and no number of ordinary parallel repetitions of the eight-for-two conversion makes it possible. This is catalysis of tensor restrictions: `C` occurs as a **tensor factor** on both sides. It does not say eight small calls plus a free auxiliary call compute the two products. No scalar rank record, speedup, asymptotic separation, or priority claim is made.

## Why eight fail and nine suffice

Both the eight-source tensor and the target have maximum square-mode slice rank `128=8·4·4=16·3+40·2`. The [transport criterion](TRANSPORT.md) applies even on the border. Every source width 4 must be written as a sum of target widths 3 and 2. The only choice is `4=2+2`, leaving no source to produce any width-3 block. Fewer than eight fail by either outside variable dimension. For nine, allocate four calls to width 3 (four rows in each call after cropping), and five calls to width 2 (eight rows per call by two repeated diagonal blocks). The direct sparse expansion has 304 distinct terms, as required.

In any number of parallel batches of the eight-source conversion the same obstruction remains: adding summands changes multiplicities but never changes the row equation `3e+2f=4`. Tensoring with any single `P(a,b)`, or with a direct sum of packets with the same width, just multiplies all widths by the same `b`, so the obstruction remains. These comparisons do not give a lower bound of nine per batch when sources are allowed to be shared in larger arbitrary groups.

## An exact activated construction

After distributing the tensor product, the source consists of eight `P(8,8)` and eight `P(16,16)`; the four target packets have widths `6,12,4,8` and multiplicities `32,64,80,160` in that order. Use these interval counts:

| Source class | Count | Width 6 | Width 12 | Width 4 | Width 8 |
|---|---:|---:|---:|---:|---:|
| P(8,8) | 8 | 0 | 0 | 0 | 1 |
| P(16,16) | 4 | 0 | 1 | 1 | 0 |
| P(16,16) | 1 | 2 | 0 | 1 | 0 |
| P(16,16) | 3 | 0 | 0 | 0 | 2 |

Checking the rows gives widths 8 or 16 exactly. Multiplicity-weighted column sums are 32,64,80,160. The repeated diagonal blocks and reshaped outside inputs are those of the constructive transport proof. The verifier expands the left tensor through these maps, with separate target and catalyst variable labels, and compares it against a literal Kronecker expansion of the right tensor. All 21,888 nonzero ordered coefficients agree, and no extra coefficient survives.

## A smaller catalyst and minimal width diversity

A second exact example is

    S = P(1,4) ⊕ P(2,4),       U = P(2,3) ⊕ P(3,2),
    D = P(1,1) ⊕ P(1,2).

Again the impossible standalone equation is `3e+2f=4` if any width-3 block is to appear. In product order (base summand, catalyst summand), a transport from `S⊗D` to `U⊗D` is

    [[0,0,0,1],
     [2,0,1,0],
     [0,0,0,1],
     [0,1,1,0]].

All 150 literal tensor-product coefficients check. Among catalysts that are direct sums of positive packets, at least two different widths are necessary for these examples, so their maximum square-mode contraction rank must be at least `1+2=3`. The displayed small catalyst attains this minimum for its conversion. For the square example, using only widths 2 and 3 also fails: a target width 9 cannot occur in a source width 8 or in a sum to 12 of widths 6,9,4,6, since the remainder 3 is unavailable.

Replay: `python3 -B catalyst.py | cmp - catalyst.json` and `shasum -a 256 -c CATALYST.sha256`. All files are local; no external source or library is needed.
