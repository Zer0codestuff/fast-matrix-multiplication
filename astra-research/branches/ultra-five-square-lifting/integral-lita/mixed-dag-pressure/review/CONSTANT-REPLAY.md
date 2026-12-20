# Leading-constant extension replay

`SCALING-CONSTANT.md` finds an effectively computable positive
scaling limit for the entropy region, along each residue of the
initial selectable log sum modulo five. The proof controls early
crossings exponentially and computes the late kernel by a
conditional binomial local limit. It does not assume equality or
inequality of the five limits.

```sh
set -o pipefail
shasum -a 256 -c SHA256SUMS-v3
python3 -B verify_two_exit.py | cmp - two-exit-verified-v2.json
python3 -B verify_shape_law.py | cmp - shape-law-verified.json
python3 -B verify_prefactor_v3.py | cmp - prefactor-verified-v3.json
python3 -B verify_scaling.py | cmp - scaling-verified.json
```

The last script evaluates ten finite cross sections at r=0,
enclosing the reversed-walk probabilities by exact finite counts
plus an explicit rational exponential tail. It independently
enumerates short words to check the killed-walk dynamic program.
The reported intervals enclose the finite cross sections divided
by their shared local-limit factor, not the limiting constants.
