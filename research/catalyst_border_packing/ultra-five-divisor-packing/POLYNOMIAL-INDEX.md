# Polynomial catalyst checkpoint

- [Proof and exact construction](CATALYST-POLYNOMIAL.md)
- [Primary source comparison](CATALYST-POLYNOMIAL-PRIOR.md)
- [Exact replay](catalyst_polynomial.py) and [expected results](catalyst_polynomial.json)
- [Earlier capped snapshot and sharp square-root exponent](EXPONENTIAL-INDEX.md)

The result applies to two-outside-saturated linear restrictions between sums of independent ordinary matrix products. All lower bounds allow arbitrary nonzero tensor catalysts returned unchanged and allow border restrictions. All upper constructions are ordinary, exact and field-independent. There is no unrestricted scalar matrix multiplication rank or runtime claim.

Replay this checkpoint and all 35 prior certificates:

    python3 -B run_polynomial.py
    shasum -a 256 -c POLYNOMIAL-CHECKPOINT.sha256

This is stored only locally for possible later inclusion in Zer0codestuff/fast-matrix-multiplication. No publication or push.
