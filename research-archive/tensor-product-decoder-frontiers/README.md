# Exact no-spill workspace frontiers for tensor-product decoders

Review package. Nothing is installed, uploaded, or run remotely. The paper
and the replay programs can be used without the original workspace or any
external service. The programs use only Python 3.10+ standard library.

From this directory:

    python3 verify_strassen.py
    python3 verify_raw_encoder.py
    python3 verify_rectangular_crops.py
    python3 verify_zeta_cover.py

The replay programs do not use input files other than the included
gauge_tangent_coefficients.json, a table of rational certificate witnesses.
Verifiers print their receipts to standard output. They perform:

* verify_strassen.py: 64 ordered coefficients each for standard and
  alternative Strassen, three signed unimodular second-compound minors,
  all 329 nonempty minors of its standard 4×7 decoder, all 128 source
  subsets for the footprint criterion, and 178 exact rational supporting
  inequalities for the alternative gauge. The last check has no floating
  confidence or external optimization dependency.
* verify_raw_encoder.py: independent finite typed execution with ordered
  products of exact 2×2 matrices over F7, charged reads/additions/products
  and live workspace in the tested schedules, and exact rational interval
  checks for the stated threshold.
* verify_rectangular_crops.py: all nonempty crops for the selected small
  full-spark rectangular kernel mixtures, compared to exact integer
  power inequalities in the claimed rank profile.
* verify_zeta_cover.py: exact symbolic coefficients, workspace and query
  ledger for finite Boolean-zeta cone fixtures.

The finite replays check algebra, stated interval certificates and
implementations on the specified fixtures. They do not replace the
asymptotic proofs in the paper. Quantitative results concern independent
decoder inputs or the explicitly constrained oriented native Strassen
span; arbitrary raw-input quantum algorithms, unrestricted MM rank and
work, and wall-clock measurements are not covered. The included
alternative physical gauge is a strict counterexample to claiming the
standard native frontier for all gauges, not a matching lower for that
other gauge. The total-work match for standard raw inputs is restricted
to the stated interval.

Portable whitelist: PAPER.md, README.md, verify_strassen.py,
gauge_tangent_coefficients.json, verify_raw_encoder.py,
verify_rectangular_crops.py, verify_zeta_cover.py, SHA256SUMS.
