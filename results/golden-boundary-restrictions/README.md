# Exact retained-rank exponents at the discrete tripartite boundary

Let ordinary N-square multiplication retain arbitrary linear subspaces on
all three modes, with dimension fractions in a fixed compact subset of
(0,1)³. In the cyclic region and on its nonnegative-margin boundary, the
minimum rank has exponent

    log_N rank = (1 + log_N(K)/4)² + o(1)   when K > 0,

where K is the least integer shortfall of a complete 5-cycle blow-up
across its three pair cardinalities. K is computable with integer binary
search; K=0 gives an exact zero tensor. Just below the cyclic boundary
the same exponent holds when the negative margin, measured in edge
units, is o(K). At equal dimensions k=ceil(τN²), τ the inverse golden
ratio, the possible subsequential minimum-rank exponents fill
[1,25/16]. A positive-density set of sizes has exponent 25/16;
Fibonacci sizes have exponent 1 and have rank zero one step earlier.

This concerns ordinary multiplication **restricted to retained spaces**.
It neither lowers the unrestricted square exponent nor claims a finite
scalar-count record or an exact general subcritical zero classification.

* [Golden boundary and uniform book amplification](golden/PROOF.md)
  proves the score/stability and shape transfer. Its appendix spells
  out the torus and paired-label lemmas used in the deduction.
* [Unequal densities in the compact interior](interior/PROOF.md)
  generalizes the weighted core and local scores.
* [Discrete theorem and Diophantine family](discrete/PROOF.md) proves
  the matching integer shortfall law.

External proof dependencies are [Bondy et al., Theorem 3](https://perso.ens-lyon.fr/stephan.thomasse/liste/triangle.pdf),
[triangle removal, Fox](https://arxiv.org/abs/1006.1300),
[Li's untwisting lemma, Theorem 2.1](https://arxiv.org/html/2611.04175v1),
and the [exact all-field rectangular rate, Vassilevska Williams](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf),
also stated in the [Lean formalization scope](https://github.com/openai/math/blob/main/lean/docs/107.md).
The finite component checks use only Python's standard library:

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    for d in golden interior discrete; do
      (cd "$d" && python3 -B verify.py | cmp - verified.json) || exit
    done

The checks enumerate the core and local support cases, test the exact
coefficient identities in finite coordinate fixtures (zeros
certified by physical support), and separately enumerate integer charts
and Fibonacci parameters. The asymptotic conclusions use the proofs
and cited results, not extrapolation from those checks.
