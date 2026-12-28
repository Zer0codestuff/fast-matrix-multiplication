# Leading additive, multiplicative and total arithmetic lower bounds for formal matrix multiplication

28 December 2026. **Unified theorem.** For arbitrary formal binary scalar arithmetic circuits over any field computing square matrix multiplication, including rational intermediate gates and division by nonzero rational functions, let A count addition/subtraction gates and M count nonscalar multiplication/division gates. In terms of the true square arithmetic exponent ω_F,

    M >= ceil(n^ω_F),
    A >= ceil(2^(ω_F/3) n^ω_F) − 3n²,
    A+M >= (1+2^(ω_F/3)) n^ω_F − 3n².

These inequalities follow from the named Li 2611.04175v1 semidirect untwisting theorem and standard asymptotic-spectrum facts. Crucially, they apply simultaneously to the same arbitrary formal circuit, not just bilinear algorithms. Conditional on the November 24, 2026 claimed all-field exponent 9/4, the nonscalar lower removes the factor two in that paper's Corollary 1.2, the additive leading lower is 2^(3/4) n^(9/4)−3n², and the total lower is (1+2^(3/4)) n^(9/4)−3n². These improve the finite-size lower bound and leading constants; they do not prove a new ordinary exponent or a matching finite-size algorithm.

The full mixed coefficient in two independent copies of all variables is the shared-output semidirect sum of a bilinear map and its input swap. The ordinary mixed coefficient makes at most one rank-two fresh source per nonlinear gate. The normalized logarithmic mixed coefficient instead makes one rank-one source per addition, with a quadratic raw-input/output debit. Both identities are literal in characteristic two without dividing by two. They yield general input-swap-isomorphic map lower bounds and joint batch bounds for circuits mixing independent square jobs. The scope is formal binary arithmetic, not arbitrary fan-in linear-map instructions, finite-field pointwise functions, verification, bit operations or hardware.

* [Full-Hessian nonscalar gate lower](full-mixed-hessian/README.md).
* [Logarithmic mixed-jet additive and joint gate lower](logarithmic-mixed-jet/README.md).

Both proofs passed independent hostile review and exact reproduction, including extension fields GF(4), GF(8) and small prime fields. Run `bash replay_all.sh` to reproduce both actual symbolic coefficient fixture banks. The named recent theoretical premises are explicitly tracked in the respective proofs.
