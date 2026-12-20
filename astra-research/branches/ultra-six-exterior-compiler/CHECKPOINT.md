# Exact exterior compiler checkpoint

No new unrestricted ordinary-square count or recursive exponent was
found in this lane. The positive result is a reusable compiler,
sharp capacity theorem, and exact algorithms for choosing and
verifying the exterior completions.

- The compiler allows arbitrary independent exterior encoders in all
  three factors when their support completes no triangle outside the
  core. The sharp total filler dimension for a square core with
  reserve widths a,b,c is k(a+b+c)+ab+bc+ca-min(ab,bc,ca), even for
  non-coordinate filler subspaces. A diagonal degeneration and a
  maximum-degree cloning argument prove this. For weighted rectangular
  capacities the proof reduces to at most 512 edge-type patterns.
- A deterministic constructive solver optimizes an exact three-way
  matroid union of independent additional deletions while protecting
  the literal-crop zeros. It emits and verifies a rank dual for its
  chosen protection chart. Separate finite-field scouts can propose
  dependent compatible erasures; every asserted output is reconstructed
  and tested over Q. A Smith-style solver checks integer extension of
  a specified compatible list, with 500 exact generated tests.
- A cyclic extension opens the **full conditional trace kernel** of
  any remaining factor after two actual encoders have been chosen.
  This can use correlated exterior/core changes that a triangle-free
  independent chart cannot. It does not improve the pinned five-square
  93 baseline in the experiments here.
- The independent dense coefficient verifier passed two 5-square
  witnesses with 93/Z, 7-square 260/Q, 9-square 525/Z, 10-square
  671/Z, and 11-square 929/Q. Each is an ordinary square, not a
  masked target. Those latter four counts are not new square bounds.
  The new 5-square supports tested in the existing exact pair-plane
  atlas did not yield an ordinary ten-square improvement.

Some comparisons isolate the compiler more closely than raw coordinate
count. For the best A36 seven-square recipe, the same coordinate
crop gives 287 before elimination and 272 after the same exact dyad
elimination; the filled formula gives 260. For one ten-square recipe
with the 792-product 10-by-11-by-11 parent, the same coordinate and
elimination control gives 691 and the exterior completion gives 680.
The separate 719-product parent gives 671 in a tested chart, but the
known ordinary ten-square bound remains 651. Each 93-product
five-square here matches the same-chart elimination control.
Details are in `matched-literal-controls.jsonl`; do not compare a
post-elimination figure to a raw-only baseline without saying so.

The parallel first-square sweep also tested 11 via the 1038-product
12-cube; independent verification is complete for the 929 witness.
Later exploratory records can remain in the live sweep log without
being part of the selected immutable checksum set. Initial unsuccessful
compiler or parser drafts are left untouched and excluded.

## Replays

From this directory:

```sh
python3 -B capacity.py | cmp - capacity.json
python3 -B integral_extension.py | cmp - integral-extension.json
python3 -B literal_brent.py 5x5x5_r93_Z_exterior*.fmm.gz \
  7x7x7_r260_Q_exterior*.fmm.gz 9x9x9_r525_Z_exterior*.fmm.gz \
  10x10x10_r671_Z_exterior*.fmm.gz | cmp - independent-brent.jsonl
python3 -B literal_brent.py 11x11x11_r929_Q_exterior*.fmm.gz \
  | cmp - independent-eleven-brent.jsonl
shasum -c SHA256SUMS
```

See [THEOREM.md](THEOREM.md) for proof scope. A filler may connect to
each leg independently, but the theorem does not impose its capacity
bound on correlated encoders that cancel mixed terms after substitution.
Also, a free linear equal-coordinate filler has no direct implication
for the exact rank of its target; those facts require the explicit
reduction witness.

Independent peer work: `lita-drift-independent-v2.json` verifies the
neighboring lane's exact tape and arithmetic independently. It uses
directed Decimal intervals and an independent parser of the 16,967
integer source products, checks the asymmetric drift margin
(>0.00002324043888), and validates the same-tape periodic exponent
bracket (2.7599525693, 2.7599525695). This does not claim a new
global matrix-multiplication exponent.

## Follow-forward

The remaining constructive gap is not another discrete crop. A useful
next direction would use correlated exterior maps whose extra triangles
cancel by an exact identity, beyond the independent-support capacity,
and produce a source-specific deletion family with an independently
verified whole-square saving. Concrete multi-size record claims should
compare against native ordinary formulas, not merely the clipped
parent that the compiler starts from.
