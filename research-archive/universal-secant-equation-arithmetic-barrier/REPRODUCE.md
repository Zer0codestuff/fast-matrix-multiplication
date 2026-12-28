# Reproduce the Lean 4 proof

This archive contains all three new proof modules, their build script, and the exact transitive local Lean source dependencies from the pinned earlier secant-degree package at commit `51cc4cfffd4c8f77ee451f5f76be68e361b4d4d1`. The environment is Lean `v4.38.0-rc2` with Mathlib revision `bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04`, recorded in the Lake manifest. No binary build products or caches are included.

From this directory, with elan and git installed:

```sh
shasum -a 256 -c SHA256SUMS
(
  cd pinned-environment
  lake exe cache get
  lake build SecantDegree.Polynomial
)
SECANT_LEAN_ROOT="$PWD/pinned-environment" ./build.sh
```

The explicit module target is intentional; only its transitive local source dependency graph is included, not the complete earlier result. The build script compiles `Projection.lean`, `Tape.lean`, and `Barrier.lean` into a fresh private output directory and checks the seven axiom reports. Each must list exactly `propext`, `Classical.choice`, and `Quot.sound`. An already prepared checkout of the pinned main environment can also be used by setting SECANT_LEAN_ROOT to its `formalization/secant-degree` directory. No old candidate olean is used.

See [AUDIT.md](AUDIT.md) for the independent clean verification and statement audit. The original candidate header in README is superseded by this completed audit; its mathematical proof statements were not changed.
