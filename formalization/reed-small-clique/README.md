# A sharp asymptotic half-degree bound for graphs with sublinear clique number

Lean 4 formalization of the [finite bound and asymptotic statements in the manuscript](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/0758a410d0673c064bc935cc81523c3888c30a6f/results/sharp-asymptotic-reed-small-clique). The graph, ordinary vertex coloring, clique number, maximum degree and chromatic number are Mathlib objects. The number of vertices is unrestricted apart from finiteness.

## Results

For maximum degree D and clique number w, set

    r = min {n in ℕ | D (w² + D) ≤ n³}
    t = max {4r, 16 ceil(log₂(D+2)), 8}.

* [Reed.chromatic](Reed/Bound.lean) proves χ ≤ min(D+1, ceil(D/2)+2t). Integer division of D+1 by 2 gives the ceiling. The proof covers D = 0 as well.
* [Reed.uniform](Reed/Bound.lean) gives an explicit modulus. For any positive integer m, put K = 2(256m)³. If D ≥ 512+K and Kw ≤ D, some proper k-coloring satisfies 2mk ≤ (m+1)D.
* [Reed.asymptotic](Reed/Limit.lean) takes a family with D tending to infinity and w/D tending to zero. For every real b > 1/2, eventually χ/D < b. This applies along arbitrary filters. Each graph can have a different vertex type.
* [Reed.sharp](Reed/Sharp.lean) produces, for any m and N, a graph with D ≥ N, mw ≤ D and D < 2k for every proper k-coloring.
* [Reed.optimal](Reed/Limit.lean) proves existence of one sequence with D → ∞, w/D → 0 and χ/D → 1/2.

This addresses ordinary vertex coloring in the stated regime. The general integer form of Reed's conjecture, list coloring, efficient sampling and priority are outside the claim.

## Proof map

1. [Basic](Reed/Basic.lean) represents blanks by `none` and proves reversibility, global maximality after a transfer and the two-donor improvement argument. [Clique](Reed/Clique.lean) proves the classwise bound w²+D. It counts a union of disjoint recipient sets in each color class.
2. [Transfer](Reed/Transfer.lean) counts unique donors and injects indexed moves into reverse moves. [Family](Reed/Family.lean) tracks forced blanks W and cap conditions I. [Mean](Reed/Mean.lean) proves the two transfer estimates, including 64 Σ H ≤ t |A| for a far vertex under conditioning. The injection tracks the actual coloring, recipient and donor together.
3. [Tail](Reed/Tail.lean) gives a discrete alternative to the exponential moment argument. Mark and force one free neighbor. Above floor(t/2), each step gives a factor of at least 16 in the tail bound. A union bound restores all nearby conditions together. With L = 2^t, the resulting inequality L |{H ≥ t−1}| ≤ |A| also holds for empty pools.
4. [Color](Reed/Color.lean) proves that the final pool is nonempty and colors the remaining vertices with a disjoint palette. [Bound](Reed/Bound.lean) handles the constants and the modulus.
5. [Probes](Reed/Probes.lean) and [Sharp](Reed/Sharp.lean) use a deterministic alternative to random deletion. The construction follows [Bartosz Walczak, Section 2](https://arxiv.org/abs/1404.0169). Finite products realize vertex multiplicities. At step r the triangle-free graph has n vertices and p stable probes, with 2n = (r+2)p. Every stable set meets at least as many probes as its size, so the complement has clique number at most p. Each color class in the complement has at most two vertices. The entire graph argument is proved in Lean.

## Reproduction

Use the Lean toolchain in `lean-toolchain` and keep `lake-manifest.json` pinned. On a fresh checkout with Elan and Git available, run

```sh
lake exe cache get
sh verify.sh
```

The cache command is optional with an existing Mathlib build. The script builds the library and runs [Audit.lean](Audit.lean), which checks the transitive axiom dependencies of all project declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The script then exports the seven named theorems and their dependencies and rechecks that export with `lake check --paranoid` using the default Lean kernel, Lean paranoid, con-leche and con-ron. The export is temporary. For a build without the additional checkers, run `lake build` and `lake env lean Audit.lean`.
