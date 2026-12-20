# Follow-up: finding the first reachable reduction

`REACHABLE-REDUCTION.md` proves the second hardness theorem, for the first reachable reduction from an initially irreducible scheme (Question 5 in Kauers–Moosbauer arXiv:2212.01175). Run the following in this directory:

```
set -o pipefail
shasum -a 256 -c REDUCTION-SHA256SUMS
python3 -B reduction_fixture.py | cmp - reduction-replay.json
```

The 15-square positive endpoint goes from 52,829 to 52,828 products using 23 ordinary two-product shears and a single merge, with all 11,390,625 coefficients checked at each endpoint. The 15-square negative control has 52,949 products, and its source graph has two legal states with neither edge reachable from its starting orientation. All 11,390,625 starting coefficients were checked. The exact proof excludes all reductions in the published shared-factor sense, including the bigger shared-factor subsets. This does not cover temporary rank increases or arbitrary larger packet replacements.
