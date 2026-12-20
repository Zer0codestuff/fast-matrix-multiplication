# Local reproducibility and provenance

Run from this directory on the MacBook Pro, with the surrounding read-only FMM checkout unchanged. Python 3 standard library suffices for exact fixture replays. The sibling helpers imported by the prototypes implement normalized sparse factors and rational elimination, not outside services. No original file or external repository was modified.

    python3 -B semisimple.py | cmp - semisimple-certificate-replay.json
    python3 -B exact_cover_encoding.py | cmp - exact-cover-replay.json
    python3 -B free_quadratic.py | cmp - free-quadratic-fixtures.json
    python3 -B permanent_bank_v2.py | cmp - permanent-bank-v2-replay.json
    python3 -B generic_bank.py | cmp - generic-bank-replay.json
    python3 -B generic_semisimple.py | cmp - generic-semisimple-replay.json
    python3 -B ../ultra-six-exterior-compiler/literal_brent.py *.fmm.gz | cmp - all-dense-brent.jsonl

The independent dense verifier uses its own FMMQ1 parser and compares all n^6 rational Brent coefficients to the target, including zeros. All nine `.fmm.gz` finite witnesses are integral. Each is a native split bilinear ordinary square formula, not a Laurent limit. None improves a serious known ordinary square benchmark. The nine checks cover 445,739 equations in total. The matching literal counts in the atlas use the same physical chart; the separate best literal count uses the sampled chart family, not a proven global crop optimum.

`type-dfa-atlas.jsonl` pins exact coordinate cuts by the three word-index lists. The seeds are `../ultra-two-square/seeds/thicken/{2x2x2_m7_ZT,3x3x3_m23_Z}.json`. `spectral-atlas.jsonl` pins the concrete A/C/B side data by parent, removed first-vertex coordinates, retained coordinate sets, graph T, fixed factors and selected labels. Sources are `../ultra1-square-seven/seam-round/7x7x7_m248_Z_standalone.fmm` and `../ultra-three-square-composition/9x9x9_m486_ZT.json`. The raw support restrictions in `large-literal-atlas.jsonl` carry source hashes, retained dimensions and explicit dropped vertex sets; no large output tape was written this round. The signed Pan and signed odd-defect source tapes were already exactly checked in their originating research paths.

`survival_entropy.cpp` is an optional C++17 floating candidate generator only. To certify stored candidate weights, use Python `survival_entropy.verify_weight_certificate` on the exact source's support list from `kit`. The arithmetic interval logs record strict positive-scale inequalities independently of numeric heuristics. The two positive certificates are weak scoped improvements over those source tapes' own raw iteration rates, not over the relevant ordinary matrix multiplication bounds. Do not count the first empty `survival-entropy-atlas.jsonl` or the failed historical `permanent-bank-replay.json` as replay evidence. `permanent_bank.py` is the frozen pre-fix implementation; use `permanent_bank_v2.py`.

Additional direct replays:

    python3 -B replay_weight_certificates.py | cmp - weight-certificate-replay.jsonl
    python3 -B conditioned_chart_probe.py | cmp - conditioned-chart-replay.jsonl
    shasum -a 256 -c SHA256SUMS

`generic_bank.py` checked 40 exact rational common-orbit fits (595 selected cancellations), plus 50 exact capped-union comparisons against brute assignment. `generic_semisimple.py` checked 35 exact rational fits, ten explicit capacity obstructions and 40 full subset audits. An independent peer checked the Galois/Rado and rational-frame incidence arguments for the general fixed-profile theorem before this checkpoint. The multi-bank extension and conditioned A theorem are proof-only here. The exact support-entropy replay also separately checks 1,531,441 source Brent equations.
