# Exact slice-width threshold for ordinary tensor rank

Part I of `PAPER.md` gives exact individual rank of arbitrary finite-field
two-slice tensors, with deterministic value and uniformly efficient optimal
tape construction (Las Vegas for moving fields unless roots supplied).
Part II establishes exact three-slice NP-completeness over F2 alone. The
strict-KCF companion `STRICT-KCF.md` is supplied unchanged.

Exact reproducibility (Python standard library and C++17, no network):

```sh
python3 -B replay.py > /tmp/slice-threshold-pencils.json
diff -u replay.json /tmp/slice-threshold-pencils.json
python3 -B uniform-replay.py > /tmp/slice-threshold-uniform.json
diff -u uniform-replay.json /tmp/slice-threshold-uniform.json
python3 -B root-value-replay.py > /tmp/slice-threshold-roots.json
diff -u root-value-replay.json /tmp/slice-threshold-roots.json
c++ -O3 -std=c++17 exhaustive-small.cpp -o /tmp/slice-threshold-exhaustive
/tmp/slice-threshold-exhaustive > /tmp/slice-threshold-exhaustive.json
diff -u exhaustive-small.json /tmp/slice-threshold-exhaustive.json
python3 -B verify_binary_consistency.py > /tmp/slice-threshold-binary.json
diff -u binary-consistency.json /tmp/slice-threshold-binary.json
python3 -B verify_kcf.py > /tmp/slice-threshold-kcf.json
diff -u kcf-replay.json /tmp/slice-threshold-kcf.json
python3 -B verify_three_slice.py > /tmp/slice-threshold-three.json
diff -u three-slice-replay.json /tmp/slice-threshold-three.json
shasum -a256 -c SHA256SUMS
```

These are finite exact proof-interface fixtures, not implementations of all
fast asymptotic algebra primitives, or a brute-force rank search for the large
hardness NO instances. The large NO fixtures use the proved rigidity and
exact module-subset enumeration. No dense-MM exponent claim.
