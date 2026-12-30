# Sharp agnostic reliable-abstention frontiers

Two standalone mathematical results in the conventional abstract adversarial-injection prediction protocol, with exact reproducible finite controls. All errors are unnormalized. Source directories below are literal immutable copies of the separate original proof and fixture sets.

1. [Known clean distribution](known-distribution/README.md): all binary VC classes (dimension at most d), full or strict censored comparator, expected clean abstention budget 0<A≤1. Sharp worst-case expected agnostic excess Θ(min(T,√(dT log(2T/A)))), and Θ(T) at zero budget. New geometric weighted trace-maxima potential handles agnostic loss, with general first-order upper and explicit oblivious noisy threshold-tree lower.
2. [Unknown clean distribution, strict censored comparator, d independent ordinary thresholds](unknown-distribution-censored-thresholds/README.md): sharp balanced exponent Θ~(min(T,d^{1/3}T^{2/3})); explicit parameterized lower Ω(min(T,T√(d/max(A,1)))) for A≤T/16 and matching balanced upper up to logarithms from Montasser's existing theorem applied separately to tasks. Already d=1 forces the 2/3 exponent. New contribution here is the noisy hidden-row lower, with the realizable hidden-row idea explicitly credited. No all-round-comparator lower is claimed in this setting, and no unknown-marginal arbitrary-VC upper follows.

The sources explicitly credit prior realizable results of Goel et al. and Blanchard et al. (especially already resolved linear-dimension mistake rate with known D), the hidden-row construction of Edelman–Goel and Blanchard et al., and Montasser's restricted agnostic bracketing bounds. Neither packet claims any actual model, data, GPU/LLM efficiency or measured implementation. No publication or independent 10/10 alert is asserted here.

Combined exact finite checks: 680,567. Run bash replay.sh.
