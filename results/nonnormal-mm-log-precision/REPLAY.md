# Exact fixture reproduction

Python 3 standard library only. Run in this directory:

```sh
python3 verify_nonnormal_schur_mm_log_precision.py > /tmp/nonnormal-core.json
cmp /tmp/nonnormal-core.json nonnormal-schur-mm-log-precision-replay.json
python3 verify_defective_eigensystem_and_mm_reduction.py > /tmp/nonnormal-defective.json
cmp /tmp/nonnormal-defective.json defective-eigensystem-and-mm-reduction-replay.json
```

The second verifier is longer: it exercises high-precision rational fixture loops including exact defective raw inputs and unknown-to-controller spectra. Neither verifier is a timing benchmark or a proof of the stochastic regularization estimates. It also exercises separate reverse-MM and balanced-QR identities, useful supporting controls but not claims of the initially stated core theorem.

`sha256sum -c SHA256SUMS` (or `shasum -a 256 -c SHA256SUMS` on macOS) checks all listed payloads.
