# One-core mixed half/thin colour theorem

In the ordinary E35 triangle sector let D=a+b and P=a+c for
each colour block. Thin means P+Q=0, where Q=b+d. Half means
P=Q=0. On all thin blocks, the signed 2×2 colour matrices are
upper triangular in the same basis with diagonal (D,P).
With just **one** half leg the second diagonal trace is zero.
Thus the three-distinct-edge part is **one** vertex M_m on the
graph (literal omitted diagonal), not two. This includes the
case one half leg and two thin legs; no projection to half is
needed in the other two modes.

The six-product repeat proof for all-thin can be specialized
term by term. For each phase (X,Y,Z), its two new products are
`P_X P_Y D_Z(out)` and `D_X D_Y P_Z(in)`. The two existing
edge receivers have the same fixed D_X P_Y pair up to sign and
can be merged. The remaining same-edge auxiliary tensor
(D_A D_B D_C+P_A P_B P_C) now has only its D term, absorbed
into any existing second repeat product, or allocated one
new all-D term if no such repeat product survives.

With h half legs and 3−h thin legs, per directed arc:
- h=1: 3 new repetitions (one outgoing and two incoming)
  and two existing receiver-pair merges.
- h=2: 1 incoming repetition and one receiver merge.
- h=3: one new all-D product, no receiver merges.
In all three cases the sector price is one core plus **one net
product per directed arc**, relative to the old existing-edge
terms *after* their known zero removals. When repeating the proof
on a non-clique graph the same-edge multiplicity counts only
actual third vertices closing the directed arc.

## Exact physical masks for h=1,2

For h=1 require a half A mask, thin B and C; for h=2 require
half A and B masks, thin C. All use m row-sum directions.
Half needs 2m native column directions and pairs completely
with the selected m row directions of its successor phase:
these two coordinate allocations are nested on their shared
axis. Thin uses m column differences and has zero pairing,
so its shared axes use disjoint allocations. The row/column
basis construction is explicit over Q. Both modes A and B have
full adapted column axes in native shape (2d,2d+1,2d+1), so
neither needs a logical potential. C is thin, where its omitted
adapted-column correction cancels identically. The h=3 algebraic
sector specialization is proved above, but this recipe only
materializes h=1,2.

Without overlapping old stock zeros, a half leg kills four edges
per directed arrow and four vertices per mark. The A and B
four edge slots are disjoint, the two vertex families share
exactly two slots per mark, and each overlaps two old
Gamma slots at (2,3). Thus an independently charged removal
count is (4m^2-2) for h=1, or (8m(m-1)+6m-4) for h=2.
The six receiver slots are either in this explicitly killed
family (which means no reservoir re-claimed there) or charged
once to merging the two still nonzero receivers. The final
clique full masked upper bound is
```
R1(d) - charged_half_drops - 16 C(m,3) + R(M_m^diag) + m(m-1).
```
Using the bound is distinct from restoring every masked input
and output or claiming an ordinary unmasked rank.

Physical replay `replay_E35_Cstar_mixed_half_thin_physical.py`.
At d8,m5 even an elementary core yields:
- h=1 with the same exact compressor, 2,333 vs 2,373;
  80 existing edge updates and 60 new repeats.
- h=2, 2,240 vs 2,310; 40 existing edge updates and 20 repeats.
Each runs all 21,381,376 exact coefficients plus three
noncommuting block tests. The native stock before face
pivots is 2,448 and 2,360 respectively, agreeing with the
uniform charge. These finite same-gauge comparisons are not
yet a head-to-head ordinary split comparison at d8.

Matched cap96 macro controls plan over 79 admissible
rectangles on the 16 allowed cells for h=1, and 71 rectangles
on the 15 allowed cells for h=2. Results are 117 and 79
strict masked prices, respectively, and zero complete
restoration wins. These counts are for two different masks,
not a disjoint sum or a global rank optimizer.
