# Arithmetic and topology of asymptotic tensor rank

Three connected results describe what numerical asymptotic rank values can be, and how they organize into algebraic varieties.

## Main results

**[Spectral arithmetic and trilinear stratification](STRATIFICATION.md).** Unconditionally, the only Strassen spectral points with polynomially many values in cubical format are ordinary bipartition flattening ranks. Equivalently, they are the only points whose values all belong to one number field, have bounded algebraic degree, or, over an algebraically closed field, have irreducible (or uniformly bounded-component) nonempty cubical sublevels. Polynomially many rank values even among split semisimple multiplication tensors would imply the square exponent is two. Assuming the November 24 exact exponent theorem (9/4), the number of distinct concise semisimple ranks is exp(Θ(n^(1/3))). At local dimension 814 there are at least 3,561,079 reducible full three-party rank sublevels, answering the order-three question left open in Zhu, Chen and Nie's November 2026 work. The proof also gives sharp degree and near-minimum-rank counts.

**[Transcendence and rectangular rank arithmetic](RECTANGULAR.md).** Assuming the exact rectangular rank formula of Vassilevska Williams, classical six exponentials implies that at least one of three explicit ordinary binary tensors of local dimensions at most 20 has transcendental asymptotic rank. No Schanuel assumption is needed for this three-tensor witness. With the additional December 11 Schanuel result as an input, the classification becomes exact: flat or rationally commensurate rectangle logs give algebraic rank; every other curved shape gives transcendental rank. There are infinite algebraically independent rank families. All algebraic relations among finite lists of rectangular ranks are computable, and even a direct sum of two algebraic-rank blocks can have transcendental rank.

**[Semialgebraic spectral optimization](SEMIALGEBRAIC.md).** Classical differential Ax and Wilkie's o-minimality give unconditional finiteness of the maximizing log profiles, global and local, of positive exponential sums over compact semialgebraic log bodies. With Schanuel and the Macintyre–Wilkie real-exponential decision theorem, algebraicity of the maximum is decidable: every active optimum is rational in the algebraic case, there is a finite effective candidate construction, and the algorithm returns the exact radical sum. This applies to arbitrary direct sums of rectangles, weighted cycles, and graphs on at most five active vertices when their named exact spectral support laws hold.

## Dependencies and scope

The unconditional statements use classical theorems and CHNVZ's 2025/2026 closed-sublevel theorem. The quantitative semisimple estimates use the late November 2026 exact square exponent preprint; the transcendental finite-witness theorem imports the late-2026 exact rectangular formula. The stronger arithmetic conclusions also import the December 11 Schanuel preprint and its classical real-exponential decidability consequence; the independent checks of its formal statement are documented at [MIT](https://math.mit.edu/~drew/schanuel/). The weighted graph applications import the specific November 27 support formulae. These are separately identified dependencies, not proofs of those recent inputs. No new square arithmetic exponent, finite rank bound, general arbitrary-tensor rank decision, or hardware performance is asserted.

## Reproduction

Run `bash replay.sh` from this directory. It verifies all checksums and replays the three standalone exact-arithmetic verifiers. Their output must match the pinned JSON byte for byte. They test finite partition counts, literal supports, exact rational identities, radical and semialgebraic coefficient calculations. The general arguments and their dependencies are given in the three proof documents; these finite checks do not prove the imported theorems.

The results were developed and independently checked within the project research team.
