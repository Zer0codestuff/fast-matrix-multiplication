# The 3 × 3 matrix multiplication rank lower-bound project — work in progress

**Research snapshot, 30 December 2026. Not a completed theorem or a new rank record.**

The target is the following **ordinary tensor rank** lower bound, over every field K:

\[
R_K(\langle 3,3,3\rangle)\geq 22.
\]

Equivalently, if AB = Σ α_i(A) β_i(B) W_i for all 3 × 3 matrices A,B, where the two families are linear forms, then the number of terms is at least 22. This is the intended theorem, **not an established result of this archive**. No rank-22 construction, rank equality, border-rank bound, or matrix-multiplication exponent improvement is claimed.

This early release separates checked local Lean components from mathematical work that is not yet fully formalized.

## What is included

- [Verified Lean source snapshots and their precise scopes](VERIFICATION.md). The foundations, literal coefficient capacities, plane capacity, no-quadric component, several residual graph exclusions, and finite graph transfer have substantial kernel-checked work. Their statements have their own explicit hypotheses. The finished local components do not establish the target theorem on their own.
- [Corrected analytic proof map](analytic-drafts/Candidate-proof-map.md). The proposed global argument, exact remaining local obligations, and the corrected hypotheses of the relevant analytic cases.
- [Elementary polynomial terminal for a moving-conic branch](analytic-drafts/Hinv-polynomial-terminal.md), a self-contained mathematical subargument under its stated kernel-data premises.
- [Odd matching plane guards](analytic-drafts/Odd-matching-plane-guards.md), mathematical local exclusions with the maximality premise explicit; only a prefix is currently kernel checked.
- [Ordinary coefficient-span-four analytic route](analytic-drafts/Ordinary-span-four.md), a statement and reduction of the independently audited alternative, with finite chart details outside this first snapshot clearly identified.

The Lean source snapshots are exact source copies of previously checked modules. The foundation directory contains the project source dependency closure and a replay plan for the physical point-capacity component. The other source snapshots are **not standalone Lake projects**: the exact available and missing project imports are listed in each import-inventory.json. Some of their prerequisites are not distributed in this first snapshot. They must be combined using a coherent source rebuild, rather than loading overlapping diagnostic and canonical module names. A fresh unified build of this archive has **not** been run.

## Prior theorem and provenance

The known all-field lower bound of 21 is due to **Andrey Ivanov**, [AIV5/mmrank21, commit cb1557b7ea80ea66fae4714628663d8c1df7a48d](https://github.com/AIV5/mmrank21/tree/cb1557b7ea80ea66fae4714628663d8c1df7a48d). The archived compatibility port of its dependency library retains the original Apache-2.0 [LICENSE](lean/foundation/third-party/Ivanov/LICENSE) and [NOTICE](lean/foundation/third-party/Ivanov/NOTICE), plus the [compatibility patch](lean/foundation/third-party/Ivanov/lean-4.38-compatibility.patch). It is credited prior work and is not claimed as a discovery of this project. The upstream challenge placeholder is not included.

The pinned verification environment is Lean 4.38.0-rc2, compiler commit f0762daa887268d43a6198ba4c4eed7f8e3ad59b, Mathlib revision bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04. See [foundation replay instructions](lean/foundation/REPLAY.md). Source hashes, exact local verification scopes and transitive axiom audit counts are recorded; no binaries or private build logs are distributed.

## Completion gates

The target theorem still needs the remaining unconditional atom-forcing geometry, all remaining exact physical residual exclusions, coherent fresh reconstruction of their dependencies, and a public-level Lean theorem with a full whole-project axiom audit. This archive deliberately does not assert a proof of the global rank-22 lower bound.
