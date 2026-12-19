# Research map: determinant divisors and the cost of fixed matrix primitives

These results concern **independent calls to a specified matrix multiplication tensor**, under arbitrary linear pre/post-processing, with lower bounds valid even on the algebraic border. They are not counts of scalar products, measurements of runtime, or a new estimate of the matrix-multiplication exponent. No external publication priority has been established.

Start with these three results:

1. [Any prescribed saturation period](PERIOD.md). For each `m≥2`, a fixed job and primitive have exact all-batch cost `2k + indicator(m∤k)`. The first batch size to reach the dimensional lower bound is exactly `m`. The construction uses only ordinary right matrices. [The 16×16 case](FIXED-PARITY.md) has costs 3, 4, **7**, 8, 11, 12, and so on.
2. [A single rectangular shape](SINGLE-GAP.md). For `b=4q+2`, one ordinary `(2q+1)²×4` by `4×4` product costs two b-square calls. For `k≤q`, exactly `k+1` calls handle `k` independent such products. Four `81×4` by `4×4` products cost five 18-square calls, not eight.
3. [Genuine tensor catalysis](CATALYST.md). A two-product job needs nine independent 4-square calls, but eight tensor `(MM2 ⊕ MM4)` produce the job tensor the same catalyst. This is not a free auxiliary call. [Without the catalyst](BATCH.md), two such jobs need exactly 17 calls.

The proof is centralized. [Common divisors of slice minors](README.md) exclude border packings, including two independent four-square tensors in one six-square tensor. [Integer transport](TRANSPORT.md) completely classifies saturated conversions between direct sums of packets `MM(a,b,b)`. [One surplus width](SINGLE-TARGET.md) and [the composite-job gap](GAP.md) are further consequences.

All input data are explicit integers; scripts use the Python standard library. Run all ten replays:

    python3 -B reproduce.py
    shasum -a 256 -c ALL.sha256

Every replay compares fresh output against the stored JSON. Full proofs, not random tests or checksums, establish the border lower bounds. No network, external coefficients, repository writes, or Flywheel service are needed to reproduce the results.
