# Exact recovery of ordinary matrix trace cycles

The input is an exact scalar oracle for a promised ordinary matrix trace cycle with two adversarial low-rank residual marginals. The free arguments are separate, and the cyclic order and two marked sites are known. A completion is the clean tensor itself, not a unique choice of physical matrix charts.

* [Sharp unique-decoding radius](SHARP-POSITIONAL-RADIUS.md). The threshold of ambiguity is \(\lceil n/2\rceil\) for adjacent marks, \(n\) at distance two, and \(\lceil n^2/2\rceil\) at greater distance. The proofs include singular clean anchors. Exact integer witnesses attain all three thresholds.
* [Three-slab list decoder](PIVOT-LIST-DECODER.md). For \(r<n\), the known-pair list has length-independent size at most \(\lfloor n/(n-r)\rfloor^3\). The oracle algorithm uses \(O(\ell n^6)\) queries under the stated large-field or characteristic-zero hypotheses.
* [Adaptive support recovery](ADAPTIVE-SUPPORT-DECODER.md). For nonadjacent marks and \(r<n\), the unique completion has a randomized \(O(n^6+\ell n^4)\)-query algorithm. This algorithm does not cover the larger far-separated uniqueness interval \(n\le r<n^2/2\).
* [Native-query lower bounds](NATIVE-QUERY-LOWER.md). Over finite fields the length term is necessary. For fixed finite field and fixed \(n\ge2\), native product probes require exponentially many queries in cycle length, even with no corruption.

The staged proof concerns promised native clean recovery and exact base-field operator expressions. It does not decide general native matrix-algebra or tensor isomorphism, does not use an oracle for integer factoring, and makes no cryptographic or scalar matrix-multiplication rank claim. The uncorrupted trace-isomorphism problem and determinant subroutines are prior art; see the primary references in the proofs. No worldwide priority claim is made.

## Reproduce the exact checks

Use Python 3 with NumPy and SymPy. The pinned replay used Python 3.13.14, NumPy 2.5.5, and SymPy 1.14.0. Check the artifact hashes and run:

    shasum -a 256 -c VERIFIED-SHA256.txt
    sh replay_all.sh

The replays use exact symbolic eigenspectrum factors and exact rank tests; small integer coefficient tables are checked with bounded machine integers. They are fixtures, not a full arbitrary-input implementation of randomized geometric chart extraction. The three-slab replay checks five accepted complete trace tensors, 767,637 coefficients. The support-learning replay includes a deliberately wrong compatible calibration and checks 531,441 coefficients for the recovered expression. The positional replay checks 18 size/length/distance configurations, including rank-one singular anchors. The appendices and exact orbit-distance note document the inherited local algebra.

The checked files and output are here; failed scouting attempts and large inputs are not packaged.
