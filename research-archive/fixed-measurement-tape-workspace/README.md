# Fixed measurement tape workspace: portable replay

Read PAPER.md for the model, theorem statements, proofs, and primary comparisons.

Requires Python 3.10+ and standard library only. Run from this directory:

    python3 -B verify.py --check

The command verifies the included replay.json and prints the exact regression summary. No network access, installations, external data, or file writes are needed. Without --check it prints a freshly computed summary. The dependent-measurement and expiry-flow modules independently enumerate small state spaces, not a simulator of hardware or floating-point arithmetic.

Files:
- PAPER.md — manuscript
- verify.py — replay driver, square-ordering check and explicit native dyad minor
- verify_measurement.py — arbitrary linear measurements, suffix rule and state-space enumeration
- verify_expiry.py — repeated-coordinate expiry profiles, exact flow enumeration and multiplicities
- replay.json — deterministic output
