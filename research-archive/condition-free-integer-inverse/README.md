# Exact full integer matrix inverse in output-size bit complexity

The mathematical proof gives a Las Vegas algorithm computing the complete exact rational inverse of any nonsingular integer matrix with B-bit entries in expected soft-O(n³(B+1)) bit operations, with a bounded per-trial failure option. It has no conditioning requirement and needs no nonclassical matrix multiplication exponent. The bound matches the worst-case explicit inverse output length, up to polylogarithms.

The algorithm combines a finite random integer gauge, graded selected inverse banks, the established BLS fractional-part and modular-solve tools, and exact verification/rounding. It goes beyond the proper fractional part by recovering the integer portions even for very ill-conditioned unimodular inputs. The exact matched prior and output-size comparison are in [PAPER.md](PAPER.md).

This is an exact bit-complexity theorem, not a fixed IEEE implementation, measured runtime, or new scalar multiplication exponent. The replay checks finite algebraic identities and failure controls using elementary arithmetic. It is not an asymptotic implementation of the BLS algorithms.

Replay with Python 3 (standard library only):

    python3 -B verify.py | diff -u replay.json -
