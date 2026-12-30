# Sharp slice-width boundary for ordinary tensor rank over finite fields

This package combines the uniform exact two-slice rank theorem over every finite field $\mathbb{F}_q$ with the fixed-width-three NP-completeness theorem over every fixed finite field of characteristic two. See [PAPER.md](PAPER.md) for the integrated theorem statements and scope, [original-threshold/PAPER.md](original-threshold/PAPER.md) (and [STRICT-KCF.md](original-threshold/STRICT-KCF.md)) for the full two-slice proof and $\widetilde O(N^a \operatorname{polylog} q)$ algorithm, and [char2-extension/PAPER.md](char2-extension/PAPER.md) for the width-three characteristic-two hardness proof.

## Reproduction

Requires Python 3 (standard library only) and a C++17 compiler for the optional small exhaustive check:

```sh
bash replay.sh
```

This verifies all `SHA256SUMS` manifests and replays all 8 exact Python verifiers plus `original-threshold/exhaustive-small.cpp` byte-for-byte.
