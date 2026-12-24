# Universal quartic circuits and sharp graph-format comparison

24 December 2026. A coherent, independently adversarially reviewed mathematical result with exact reproducibility checks. These bounds are conditional on explicitly named recent unrefereed spectral geometry, exact trilinear rank and crossing theorems. They do not prove a new ordinary square matrix multiplication exponent or a measured numerical speedup.

## Universal quartic circuit upper

For every fixed field, the universal unrestricted division-free scalar circuit exponent of arbitrary fixed fourth-order coefficient tensors of maximum side n, on grouped powers, has the upper bound **500/351 < 1.425** (up to any positive exponent slack). The source is not required to be a graph tensor or a separated rank decomposition. This improves the previous public 1.799 upper ([prior tetrahedral-quartic theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/2105c9dad838046526a79c475cfcc70f7f079294)). The Dec17 Alderliefste lower bound is sqrt(3/2), approximately 1.22474. The new upper closes about 65% of that interval. It does NOT improve the unit K4 graph contraction exponent or establish a sharp universal constant.

The construction couples weighted perfect-matching source tensors with four skew trilinear source factors. Each actual mixed word of the finite source portfolio is evaluated via a literal pair-cut and trilinear table construction; no general submultiplicativity of higher-order circuit complexity is assumed. The proof uses the named late-2026 spectral geometry comparison, Liu's Dec22 stationary four-vector comparison, Zhu–Ren–Liu's simultaneous integral crossing, and the sharp universal trilinear format rank upper of Alman–Conner–Michałek–Vassilevska Williams. See [QUARTIC.md](QUARTIC.md) for precise dependencies, geometry and exact constants.

## All-order general versus graph format

The sharp finite-budget spectral comparison improves Zhou's factor 2(k−1)/k to sqrt(2−2/k) for k sites, with equality in the Euclidean simplex geometry. It yields the conditional universal circuit comparison between the worst graph-tensor and general format exponents, now within a factor strictly below sqrt(2) for every fixed order. The proof gives the weighted budget version and explicitly handles each mixed graph word. The sharp ratio of the two circuit exponents themselves is not asserted. Classical CAT(0) ball intersection theory is credited; the new tensor capacity and circuit comparison is the point of the application. [FORMAT.md](FORMAT.md) also contains the supporting earlier matching-source upper 1.46969, superseded by QUARTIC.md's stronger bound; this is one coherent package.

## Reproduction

Run `bash replay.sh`. The two independent exact standard-library checkers validate rational constants, weighted geometry controls, literal coefficient-network rearrangements and finite combinatorial inequalities. The proof arguments and named primary dependencies are explicit. Finite tests are not independent proofs of the cited unrefereed theorems. No hardware results are reported.
