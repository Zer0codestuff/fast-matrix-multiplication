# Recursive Strassen: sharp joint rank expansion and communication

[PAPER.md](PAPER.md) gives the statement, exact model, proofs,
and matched comparisons with prior communication bounds.

The portable certificate uses only the Python 3 standard library.
From this directory, verify it without creating or changing any files:

    python3 verify.py | diff -u certificate.json -

A successful replay is silent after the comparison. The script
checks the seed tensor, joint rank certificate, and integer
unit minors described in the paper. The compact rank-class
proof in the paper can also be checked without running code.

This is not a new arithmetic exponent or a communication lower
bound for unrestricted matrix multiplication.
