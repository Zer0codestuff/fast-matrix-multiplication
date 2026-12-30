# Foundational source replay

The files under src/ include the 194 prior Ivanov modules actually used and verified, four exact literal-tape bridges, and the exact native/rectangular/point-capacity source dependency closure. The upstream challenge placeholder is excluded. Dependencies on Lean, Mathlib and their libraries are external.

Toolchain: leanprover/lean4:v4.38.0-rc2 (commit f0762daa887268d43a6198ba4c4eed7f8e3ad59b).
Mathlib: bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04.
The source snapshots were made from successful local builds using this pinned toolchain; the generated archive replay script has not yet been run on a fresh public checkout.

From this directory, provision exactly the pinned Mathlib dependency (the included Lake file and reference lockfile specify it). With Elan, Lake and the dependencies installed, the usual setup is lake update, followed by appropriate Mathlib cache retrieval or building any missing Mathlib modules from the pinned source. A source build can be substantial. Use lake env python3 replay_foundation.py to compile the supplied modules in the exact dependency order and then run the supplied audit scripts. The script refuses a different Mathlib commit or compiler commit. It writes only a new local output directory; no old project object files are imported. The actual historical runs were serialized with a memory guard; the replay script likewise invokes Lean with one job and a 2 GiB limit for proof modules.

After compiling, the top-level local statements may be inspected in StrongPointcap, RectHyperplane, and Floor21Bridge; the supplied audit/StrongPointcapAudit.lean loads the 38 compiled rectangular/point-capacity modules with their private proof bodies and checks standard transitive axioms. The prior Ivanov library audit is separately supplied under audit/. A successful local replay is still not the target rank-22 theorem.
