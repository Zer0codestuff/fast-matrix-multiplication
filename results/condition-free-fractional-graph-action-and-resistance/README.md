# Condition-free fractional graph powers, action and inverse energy

For a signed symmetric diagonally dominant positive-semidefinite graph matrix L, positive diagonal mass matrix M, and fixed rational `0 < alpha < 1`, define

```
H = M^(-1/2) L M^(-1/2)
A = M^(1/2) H^alpha M^(1/2).
```

All weights, masses and vector entries are compact dyadics, with binary-encoded exponents and significands of at most `ell` bits. The algorithms below require randomized expected bit work

```
(m+n) poly_alpha(ell, log((m+n+2)/delta), 1/epsilon)
```

with success probability at least `1-delta`. There is no separate dependence on the numerical condition number, the numerical weight or mass range, or their logarithms. Input encoding lengths still count.

## Results

* [Literal graph for arbitrary masses](arbitrary-mass-literal/PROOF.md). Construct an actual signed SDD graph on the original vertices that approximates A within `1 +/- epsilon` in Loewner order, with exactly the same kernel and `O(n epsilon^-2 log(n/delta))` edges with high probability. Ordinary Laplacians give ordinary nonnegative-weight Laplacians. There is no restriction on the mass ratio or on the condition of a diagonally scaled matrix.
* [Equal-mass construction and compact Schur subroutine](literal/PROOF.md). A simpler construction for `M=I`, including the finite-bit positive randomized Schur sampling used by the general proofs.
* [Arbitrary-mass representation](representation/PROOF.md). For arbitrary positive M, construct a near-linear-size positive graph-Schur form that approximates A in the same relative spectral sense. The representation uses exact tree differences, independent mass offsets and small graph Schur forms. It is not a literal sparse graph on the original vertices.
* [Action, solving and all-pairs resistance](action/PROOF.md). For arbitrary signed compact x and compatible `b in range(A)`, produce represented outputs satisfying
  ```
  ||yhat - A x||_(A^+) <= epsilon ||x||_A
  ||xhat - A^+ b||_A <= epsilon ||A^+ b||_A.
  ```
  Preprocess near-linear compact data to answer all compatible terminal inverse-energy queries `b^T A^+ b`, simultaneously to relative error `epsilon`, in time polynomial in the encoded widths and ordinary logarithms and `1/epsilon`. The compatible terminal family is `e_i-e_j`, `e_i+e_j` or `e_i` as allowed by the kernel. The signed case uses the ordinary double cover.

The action output is an exact represented range vector (sparse incidence divergence); the solve output specifies exact compact tree drops with a free-root gauge. Both are legitimate finite-bit representations. Neither promises independently rounded ordinary potential coordinates, componentwise relative accuracy, or the expanded inverse matrix. The arbitrary-mass literal graph theorem is stronger than the implicit representation; the latter also supplies the common primal/dual Schur chart used by the direct inverse-energy query algorithm. There is no hardware or ordinary matrix multiplication exponent claim.

## Comparison

[Cheng, Cheng, Liu, Peng and Teng (COLT 2015), Theorem 1](https://proceedings.mlr.press/v40/Cheng15.pdf), gives a nearly linear-time sparse-factor construction for powers of Laplacian matrices, with a work bound depending polynomially on `log(kappa/epsilon)`. These proofs remove that numerical-scale dependence in the explicitly represented compact-bit graph interface, and allow arbitrary positive diagonal masses for the literal graph, Schur and action interfaces. This does not claim a lower bound against all possible earlier methods or contradict a conventional individually rounded-vertex precision requirement.

The scalar resolvent integral, operator monotonicity, approximate graph Schur complements, and Johnson–Lindenstrauss resistance sampling are established techniques. The new steps are localization across occupied scale windows without visiting numerical exponent gaps, the mass-max representative forest and simultaneous primal/dual Schur reductions, center-reserved low-scale contractions and recursive Schur graphs, and compact finite-bit execution and path queries. The proofs use the [condition-free compact signed energy solver and resistance sketch](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/56d872fbc5163e86890447751fb52c97be19d83c/results/condition-free-signed-energy-laplacian-linear-writable) and attribute the other imported results in place. No Gaussian sampling result is claimed.

## Reproduction

Run `bash replay.sh` (Python 3 and `shasum`). It verifies the manifest and reproduces all four exact rational fixture streams byte for byte. The fixtures test the algebraic identities, local Schur and representative bounds, positive clique sampling expectations, mass offsets, center-reserved contractions and exterior cut bounds, covariance factors and compact signed path arithmetic. They are not timing benchmarks or substitutes for the proofs of the asymptotic guarantees. The proofs have undergone independent internal hostile review; they are research notes, not an external peer-reviewed publication.
