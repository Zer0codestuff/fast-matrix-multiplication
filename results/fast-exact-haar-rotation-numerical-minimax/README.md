# Fast exact Haar-moment rotations and numerical minimax matrix multiplication

Two classical numerical linear algebra results, with finite exact checkers.

## Results

* **All fixed orders, every dimension.** For any fixed integer \(t\ge1\), a finite weighted real orthogonal or complex unitary distribution matches all Haar real entry moments through degree \(2t\), or complex balanced moments of bidegree through \((t,t)\), respectively. Every draw in sufficiently large dimension is a constant number of standard cosine/Fourier transforms interleaved with monomial maps. Every draw has \(O_t(d\log(2d))\) ideal scalar application cost. A uniform sampler for the exact rotation description takes expected \(O_t(d\log(2d))\) word operations/random bits, without a dense precomputed table. Expensive weight computation is confined to a rare branch of probability \(d^{-K}\) for a fixed sufficiently large \(K\), while all accepted words still have the fast transform structure.
* **Low entropy at dyadic dimension.** Using the established strongly explicit approximate finite-algebraic family of O'Donnell–Servedio–Paredes at one fixed base precision, exact weighted Haar moments can instead be obtained with optimal-order expected \(O_t(\log(2d))\) truly random bits and expected polylogarithmic description-generation time. Each rotation applies in \(d\,{\rm poly}_t(\log(2d))\) scalar operations. This is weighted, expected-time sampling, not equal-weight circuit sampling or a growing-order theorem.
* **Optimal leading fourth-moment transform count.** In real and complex dimensions the first two balanced moments are exact using just two monomial layers and at most one standard transform, with a rational mixing coin. At dyadic dimension the expected number of norm-preserving two-coordinate mixing gates is \((1/2+o(1))d\log_2 d\), optimal in the literal pair-gate model, even allowing nonuniform variable-length tapes, free monomial maps, and random gate choices.
* **Exact numerical minimax error.** For a fixed bilinear matrix-product error map, the fast product-preserving random basis law attains the best possible worst-input squared Frobenius error over all basis-randomization distributions at fixed \(P=\|A\|_F^2\|B\|_F^2\) and \(Q=\|AB\|_F^2\). The exact answer involves two orthogonal coefficient sectors in the complex case or three in the real case. For independent centered equal-relative-variance multiplier noise the exact minimax scale at \(Q=P/k\) is \(\sigma^2\Phi/(mnk^2)\), where \(\Phi\) is the sum of squared rank-one coefficient masses in an \(m\times k\) by \(k\times n\) formula. The standard coefficient-mass lower gives worst normalized MSE at least \(\sigma^2mn/R\) with \(R\) scalar products. This lower is not for deterministic round-to-nearest hardware.

## Prior and scope

Du–Cheng–Ma, [arXiv:2609.06528v1](https://arxiv.org/pdf/2609.06528v1), Appendix F Lemma S18, already established positive same-support covariance reweighting for exact unitary designs; their Remark 1 explicitly notes the unresolved efficient classical weight-computation/sampling issue. The present contribution is uniform efficient **expected** classical sampling for the specified fast Fourier/cosine proposal and finite-algebraic dyadic proposal, by rare-branch reweighting with exact moment computation independent of the amplification exponent. We do not claim first exact design, the underlying covariance reweighting lemma, or a sampler for their particular architecture. Additional primary comparators and the standard entropy and tensor-norm credits are in the proofs.

Ideal scalar arithmetic application and exact finite description generation are distinguished throughout. No equal-weight, variable-order, actual finite-width transform, hardware speed/power, cryptographic, or ordinary matrix multiplication exponent claim.

## Proof and exact replay

* [All-order expected sampler](all-orders/PROOF.md)
* [Fourth-moment and numerical minimax theorem](fourth-moment/PROOF.md)

Run `bash replay_all.sh` from this directory. The standard-library Python checkers exercise the finite exact constructions and identities; the asymptotic and analytic parts are established in the proofs, not inferred from tests.
