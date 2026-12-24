# Three-wise matrix multiplication and exact hypergraph contraction

**Balanced three-wise matrix multiplication has arithmetic exponent at most 3.598**, conditional on the late-2026 exact graph-contraction and spectral geometry inputs listed in the proof. In contrast, [Bringmann and Gorbachev, Theorem 1.2](https://arxiv.org/html/2612.27091v1) give the previous explicit 3.8403 bound on 16 December 2026. The numerical improvement closes about 28.8% of the previous explicit gap above the input and output dimension exponent 3. It is a direct consequence of the project’s earlier tetrahedral circuit bound and the existing shadow-graph comparison of Zhou, [arXiv:2611.38525v1, Corollaries 6.11 and 6.29](https://arxiv.org/html/2611.38525v1), retained as [Theorem 5.8 and Corollary 6.31 in v3](https://arxiv.org/html/2611.38525v3). We give an explicit coordinate implementation of this consequence; the abstract hypergraph-to-graph exponent inequality is not new.

For three dense n × n × n arrays X, Y, Z the algorithm computes every entry

    T[i,j,k] = sum_l X[i,j,l] Y[i,k,l] Z[j,k,l].

It uses O(n^(3.598+ε)) operations over each fixed field for any fixed ε>0. For short signed integer inputs it gives a deterministic bit algorithm with the same exponent up to arbitrary fixed slack: use the fixed rational graph circuit modulo a suitable prime power, then recover the centered integer outputs exactly. This also improves the dense exact weighted 4-hyperclique bound. It is not a new ordinary square matrix multiplication exponent.

## Proofs

- [THREE-WISE.md](THREE-WISE.md) gives the full reduction. Each three-site shared label is exactly a coordinate restriction of a triangle with edge dimension n^(1/2+o(1)), by the classical progression-free induced matching construction. Four such triangles, one per shared label, combine to a tetrahedral graph with edge dimension n^(1+o(1)). The previously reviewed [tetrahedral circuit bound](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/2105c9dad838046526a79c475cfcc70f7f079294/results/tetrahedral-quartic-circuits) bounds the scalar contraction; reverse differentiation returns all entries.
- [HYPERGRAPH.md](HYPERGRAPH.md) extends the exact replacement to arbitrary fixed weighted hypergraphs. Route each shared index of weight w on any cycle of its incident sites, using edge weight w/2 with arbitrarily small exponent slack. This preserves local input dimension exponents and introduces no extra sites. It is an explicit unconditional coordinate construction for a special case of the existing graph-shadow comparison, not a new general abstract exponent inequality or a claim that every graph compiler or every arity attains an improved exponent.

The numerical exponent 3.598 uses the earlier tetrahedral circuit theorem with its named recent unrefereed spectral, integral crossing and rectangular-rank dependencies. No claim is made to prove those inputs here. The exact coordinate reduction and reverse derivative are independent of them. The work does not improve the existing output-linear thin threshold for three-wise multiplication, claim a new triangle-listing or min-plus exponent, or assert measured hardware speed.

## Reproduction

Run `bash replay.sh` in this directory. The two exact finite verifiers test progression-free and average-free shells, induced matching and weighted hypergraph coordinates, unit-width and irregular full-contraction coefficients, exponent arithmetic and centered modular recovery. Both output JSON streams must match their pinned bytes. These checks complement the mathematical arguments; they do not prove the imported theorems.

Developed and independently checked within the project research team.
