# Finite prefactor extension

`SHARP-PREFACTOR.md` characterizes the exact logarithmic cost
transition for the same integer template library and its entire
growth cone. The entropy region has a sharp inverse square-root of
the log correction, and the affine and exit regions have constant
prefactors, including the shared critical ray. The proof uses
generating-function tilt, binomial mass and a finite stopping
argument. Faces are absorbed at constant factor, so the scale also
holds with linear work counted in the template model.

```sh
set -o pipefail
shasum -a 256 -c SHA256SUMS-v2
python3 -B verify_two_exit.py | cmp - two-exit-verified-v2.json
python3 -B verify_shape_law.py | cmp - shape-law-verified.json
python3 -B verify_prefactor_v3.py | cmp - prefactor-verified-v3.json
```

The last script computes exact finite integer budgets on six scales,
with independently structured three-axis checks on nine shapes. Its
display of scaled ratios is a finite illustration, not the proof
of the asymptotic prefactors. Earlier provisional files not listed
in this manifest are not part of the packet.
