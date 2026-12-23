# Cactus and smoothable ranks of rectangular matrix multiplication

`PAPER.md` contains the theorem, proof, and source comparison. The main result is the exact cactus and smoothable rank `ceil(7t/2)` of the full 2×2 by 2×t matrix multiplication tensor over every characteristic, plus the exact 15 and 20 results and broader stated lower bounds. These are ranks defined using the span of an actual finite scheme. They are **not geometric border-rank lower bounds**.

The optional exact witness replay takes Python 3 and SymPy:

```sh
python3 verify_witnesses.py
```

This checks the primary Alekseev–Smirnov 13-term width-four Laurent tape and its distinct primitive span. The proof does not depend on this computation except for illustrating the gap and checking the known border upper.

To additionally check the two classical Hopcroft–Kerr upper bounds, download the source triad files `2x3x3_tensor.mpl.bz2` and `2x3x4_tensor.mpl.bz2` from the linked [Lille catalog](https://fmm.univ-lille.fr/) into a directory, then run:

```sh
python3 verify_witnesses.py --lille-dir /path/to/that/directory
```

The script checks their SHA-256 digests, parses only literal integer matrices, and verifies all ordered coefficients after the standard shape permutation. It does not access the network or run Maple. `REPLAY.json` contains the resulting exact counts and source digests. The source archives themselves are not bundled.
