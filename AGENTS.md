# Fast matrix multiplication

The root contains explicit bilinear schemes, construction scripts and an exact C++ verifier. The obstruction directory covers grouped lifting. The astra-research branches contain experiments, including incomplete searches.

## Verify from the repository root

```sh
mkdir -p .local
c++ -O3 -std=c++17 -Wall -Wextra -Werror verify.cpp -lz -o .local/verify
.local/verify astra-research/branches/astra-D/*D79-cross-group.txt.gz
python3 -B astra-research/verifica_313_ternario.py
python3 -B obstruction/verify.py
python3 -B obstruction/transfer.py
```

For Strassen error bounds, follow [the adversarial replay](astra-research/branches/neon-continuation/ADVERSARIAL.md#replay-and-context) with assertions enabled. It needs NumPy, SciPy and SymPy, but no LITA checkout.

For the first-order signing theorem, run `python3 -B astra-research/branches/neon-continuation/signing.py` with assertions enabled. This standard-library replay checks the local inequalities in [the proof](astra-research/branches/neon-continuation/SIGNING.md).

For the [Schatten norm theorem](astra-research/branches/neon-continuation/SCHATTEN.md), run `python3 -B astra-research/branches/neon-continuation/schatten.py` with NumPy and assertions enabled. Keep the recursive rank-seven tree assumption explicit. Run `python3 -B astra-research/branches/neon-continuation/hybrid.py` for the [mixed product budgets](astra-research/branches/neon-continuation/HYBRID.md) with classical fallback.

For the [bilinear product and error frontier](astra-research/branches/neon-continuation/FRONTIER.md), run `python3 -B astra-research/branches/neon-continuation/frontier.py`. This standard-library replay checks the constants and finite identities. The asymptotic construction is nonuniform.

For the SP-07 upper bound, run `lake exe cache get`, `lake build` and `lake env lean Audit.lean` in `formalization/sp07/`. Run `bash results/normal-spectral-matching-below-one-point-four-nine/replay.sh` from the root for the exact Python checks. The formalization proves an upper bound only.

For the sharper SP-07 estimates, run `bash results/normal-spectral-matching-paired-tails/replay.sh` with Python 3.13 and `python-flint==0.9.0`. The two-line ceiling applies only to the transfer model.

For the SP-07 unitary flow and four-channel construction, run `bash results/normal-spectral-matching-unitary-flow/replay.sh` with Python 3.13 and `python-flint==0.9.0`. The 1.43 estimate uses the operator norm.

For the independent SP-07 three-channel certificate, run `bash results/normal-spectral-matching-three-channel/replay.sh` with Python 3.9 or later. Keep the contributor's checker and data files unchanged. `pairs.py` is a floating-point cross-check only.

LARGE-FILES.sha256 lists large local artifacts by repository-relative path. Run `shasum -a 256 -c SHA256SUMS` inside the corresponding local archive to verify its contents. An archive can include partial outputs. A checksum establishes file integrity only.

## Do not

- Do not commit .local, caches, secrets or blobs over 5,000,000 bytes. Check staged sizes because ignore rules list individual paths.
- Do not overwrite archived evidence or publish research without explicit permission.
- Do not claim a global rank bound from a restricted search or a performance gain from a product count alone.
- Do not treat a lower bound on a certificate class as a lower bound on adversarial or observed IEEE error.
