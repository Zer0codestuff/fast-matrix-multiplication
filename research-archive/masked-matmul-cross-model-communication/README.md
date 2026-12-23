# Edge partitions and the communication of masked matrix multiplication

The manuscript `PAPER.md` gives a finite graph-partition characterization in two distinct algorithmic models: literal coordinate products with arbitrary linear re-synthesis, product repetition and slow intermediate storage; and unrestricted exact rational computation with a true write-only output sink and no spill. It also proves a bounded-error finite-field query analogue for classical measured bank selection and quantum addresses within a bank, and exact incidence-cost exponents for fixed mask tensor powers.

The upper is ordinary output-resident masked multiplication; it does not claim simultaneous subcubic arithmetic work, faster practical execution, an unrestricted nonnative spilling theorem, or a new numerical multiplication exponent. Model and prior-art distinctions are stated in the paper.

## Exact regression checks

Run from this directory, using Python 3.10+ and its standard library:

```sh
python3 -B verify.py --check
```

The check regenerates and compares the deterministic JSON receipt `replay.json`. Individual scripts test symbolic-rank/finite affine Fourier projector and entropy consequences (`verify_query.py`), low-list and exact edge-type conditional incidence counting (`verify_entropy.py`), and determinant routing of mixed repeated occurrence coefficients over four finite fields (`verify_routing.py`). Each script prints JSON. These are small exact diagnostics, not substitutes for the proofs or claims about hardware timing.

The finite graph grouping optimum is an offline mathematical cost. The compiler for powers of a fixed mask uses short-block type partitions and output-size enumeration as detailed in §5 of the manuscript; the diagnostics do not implement a production-size optimization engine.

