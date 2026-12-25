# Condition-free signed Laplacian solving with near-linear bit work and writable space

A certified Las Vegas algorithm for **arbitrary signed** Laplacian/grounded Laplacian systems in relative energy norm. The graph has $m$ edges and $n$ vertices; weights and RHS entries are compact dyadics, with at most $\ell$ bits for the integer significand and signed binary-encoded exponent. Assume connectivity and consistency (or solve components separately). For tolerance $0<\varepsilon<1/2$, the theorem computes a potential represented by one exact compact dyadic difference per oriented maximum spanning tree edge, with the ground potential fixed at zero. For every accepted output,

$$
 \|\widehat{x}-x\|_L\leq\varepsilon\|x\|_L,\qquad x=L^+ b
$$

(up to additive constants in ungrounded systems). Its **actual expected bit work** and **writable bits**, respectively, are

$$
 (m+n)\operatorname{poly}(\ell,\log(m+n),\log(1/\varepsilon)),
 \qquad
 n\operatorname{poly}(\ell,\log(m+n),\log(1/\varepsilon)).
$$

The graph input is immutable, output write-once. Neither bound depends on the numerical exponent spread, the ordinary condition number, or even its logarithm. The energy solve extends to symmetric positive definite diagonally dominant matrices with signed offdiagonals by the classical double-sheet lift. Its potential output is a path-sum representation, not an array of independently rounded vertex values.

Two further guarantees follow in the graph model:

* An **exactly feasible electrical flow** with energy at most $(1+\varepsilon)$ times the optimal energy. Store compact dyadic non-tree currents and the exact tree-routing rule for the signed residual. This representation satisfies conservation without a huge expanded tree-current mantissa.
* Simultaneous all-pairs effective resistance relative approximation via a near-linear preprocessing sketch and near-linear sketch/writable size for fixed accuracy, using an $\varepsilon^{-2}$ multiplicative factor and polylogarithmic dependence on failure and encoded input widths. Queries use the same per-pair relative guarantee independently of numerical exponent spread.

## Why the representation matters

A three-edge weighted grounded tree forces $\Omega(H)$ significand bits in individually stored vertex potentials for constant relative energy accuracy when the only large exponents are of size $H$ encoded in $O(\log H)$ bits. Exact tree differences avoid that obstruction. The solution representation is a legitimate finite object and the distinction is essential, not a hidden exact-real arithmetic assumption.

## Proof structure and comparison

- [WINDOWS.md](WINDOWS.md): the inverse in maximum-spanning-tree normalized coordinates decays with the separation of edge-weight scales. Local deletion of very weak edges and contraction of very strong edges give uniformly bounded-scale substitute inverse actions. This also produces resistance sketches.
- [CERTIFICATE.md](CERTIFICATE.md): a stable two-direction normalized path action permits a deterministic residual certificate, exact feasible flow recovery, and extension to signed SDD.
- [SPACE.md](SPACE.md): simultaneous raw input passes and bounded-weight sparse preconditioners give the near-linear writable-space guarantee.

Classical maximum spanning tree preconditioning and the maximum principle are credited. Ordinary sparse normwise solvers and spectral sparsifiers are the external algorithmic primitives. [Spielman–Srivastava, arXiv:0803.0929v4](https://arxiv.org/pdf/0803.0929), Theorem 2, gives resistance sketches with logarithmic dependence on numerical edge-weight ratio; the new localized construction removes that dependence in actual bit complexity. [Peng–Sachdeva–Zhang–Zhao, December 2026, arXiv:2612.03239v1](https://arxiv.org/html/2612.03239v1), Proposition 8.1, treats nested resistance partitions for Eulerian sparsification, not this signed solve. [Farfan–Ghadiri–Yang, STOC 2026](https://arxiv.org/html/2511.16570v1) and [Ghadiri–Nguyen–Yang, SODA 2026](https://arxiv.org/html/2504.19054v2) study stronger entrywise inverse/solution questions under different RHS and representation constraints. We do not claim relative entrywise accuracy on signed potential coordinates. The recent expander resistance sketch accuracy dependence is not improved.

Each mathematical proof section was independently adversarially reviewed, and all exact finite replay outputs were independently reproduced. Run bash replay.sh for the three standard-library exact checkers and manifest. They test identities and finite controls, not asymptotic runtime or hardware.

**Scope:** general undirected weighted graph, signed energy-relative solve, exact represented flow, signed positive definite SDD via lift, and resistance sketches. No general directed system, all-pairs Green inverse, exact midpoint rounding, ordinary dense matrix multiplication exponent, individual fixed-mantissa potential output guarantee or hardware benchmark.
