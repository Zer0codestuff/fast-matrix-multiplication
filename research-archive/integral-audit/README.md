# Integer block multiplication audit, 22 December 2026

**Verdict.** The 48-call construction and the explicit 336- and 720-product formulas passed exact independent checks. We found no earlier matching integral construction in the public sources checked. World priority and optimality remain unestablished. This computational and mathematical review has not undergone external peer review.

## Precise claim

Let R_Z(a,b,c) denote the least length of a bilinear algorithm with integer coefficients for an a by b matrix times a b by c matrix. Each product places an A-linear form before a B-linear form. Then

    R_Z(4a,4b,4c) ≤ 48 R_Z(a,b,c)    for a,b,c ≥ 2.

This works over every unital associative ring by interpreting the integer coefficients centrally. The inputs may have noncommuting entries. A block call is a full inner matrix multiplication. The scalar 4 by 4 integer rank-48 question is outside this claim. The proof gives an upper bound and makes no optimality, speed or new asymptotic record claim.

## Independent proof check

1. The local D1069 file contains 48 triples of 16 coefficients. For leg i, only parameters i and i+1 modulo three occur. Every denominator on that leg involves only parameter i. Across the three legs a common denominator for each summed identity is t0(t0−1)t1²t2(t2−1). Dividing at runtime is unnecessary.
2. After clearing this denominator, all 4,096 residuals have separate degrees at most (4,3,4). The checker derives these bounds from the individual monomials, including the target term. It evaluates exactly over the integers on {2,…,6} × {2,…,5} × {2,…,6}. All 409,600 coefficient tests passed. Repeated univariate interpolation forces every residual polynomial to vanish identically over the integers. This finite grid is conclusive because it exceeds the degree in each variable. Flipping the sign of one entire summand produced 48 wrong entries at (2,3,5).
3. Each monomial separates into endpoint functions. An A term has form F0 A G1, a B term F1 B G2, and the output map applies G0 on the left and F2 on the right. Expansion gives (G0 F0) A (G1 F1) B (G2 F2). Products within each parenthesis use only one matrix and its allowed inverses. The three independent parameter rings tensor over the integers, and evaluation of a pure tensor as X0 A X1 B X2 is trilinear. This applies the scalar identities coefficient by coefficient without commuting a matrix past either input. All input terms can be added before the inner call, then the linear output maps applied to its result.
4. For d ≥ 2 take direct sums of integer companion matrices of x²−x−1 and x³−x−1. Every such d is a sum of twos and threes. Both polynomials take values −1 at 0 and 1, so each companion and its shift by the identity have determinant ±1. The inverses are integral. The middle parameter has no t1−1 denominator. Consequently the same proof also allows b=1 by choosing T1=[1], while retaining a,c ≥ 2. This observation does not permit a=b=c=1.
5. The independent implementation also evaluated the actual block maps on dense inputs over 2 by 2 integer matrices at inner shapes (2,2,2), (2,3,3), (5,4,3) and (2,1,3). These examples check orientation and implementation. The general proof is in steps 1 to 4.

## Explicit certificates

The independent checker recomputed every ordered monomial coefficient with arbitrary-precision integers. It read the pinned factors directly and did not invoke the discovery code.

| Local witness | Products | Coefficients checked per witness | Errors |
|---|---:|---:|---:|
| D1041, D1046, D1047, two signed 8 by 8 variants | 336 | 262,144 | 0 |
| D1070, format (8,8,12) | 528 | 589,824 | 0 |
| D1071, format (8,12,12) | 720 | 1,327,104 | 0 |

For the two signed variants every coefficient lies in {−1,0,1}. The main variant is an exact unimodular rebase of D1047, checked on all three factors of every product. The second uses additional local changes. Their existing symbolic circuit verifier reproduced 2,747 and 2,732 additions/subtractions respectively. The 343-product Cenk–Hasan comparison in the local archive uses 1,314. Multiplication savings alone do not imply faster execution. D1070 is a correctness example only. Solven already lists an integer 508 for that shape.

The [8 by 8 signed construction](../../astra-research/branches/astra-E/integral336-ternary/README.md) and [general construction](../independent-integral-vertex-dilation/README.md) have different derivations. The general inequality by itself does not imply signed ternary coefficients. The odd-square results use a separate [Pan aggregation construction](../../astra-research/branches/astra-E/integral-square-next/README.md).

## Priority and comparison

- [Lille 336](https://fmm.univ-lille.fr/8x8x8.html) and [Lille 720](https://fmm.univ-lille.fr/8x12x12.html) already attain these counts by Kronecker composition. [Dumas, Pernet and Sedoglavic](https://arxiv.org/abs/2603.18699) and [the later recursive work](https://arxiv.org/abs/2609.12027) explicitly require an inverse of two. [Li, Wang and Hu](https://arxiv.org/pdf/2607.15069) previously parameterized rational rank-48 formulas and discuss the integer question in section 6.4.
- The [Perminov status table](https://github.com/dronperminov/FastMatrixMultiplication/blob/8e63d7055ba069f383fd67d16b3e4ac46bfc4828/schemes/status.json) and [Solven catalogue](https://github.com/solven-eu/matmulcatalog/blob/55b8649e3adefbeb9c754118341cd7b3c5b77b74/docs/catalog.json) give matching integer comparators of 343 and 735. The checker verified both explicit Perminov algorithms over the integers. The local improvements are 7 and 15 products relative to those benchmarks. The catalogues overlap and do not exhaust the literature.
- The two Lille downloads were checked directly under all eight possible row/column orientations. The unique valid layout has both inputs column-major and output row-major. All individual summands have fractional content. For a stronger distinction use the trace test in [Moran, Schwartz and Yuan, section 3.2](https://arxiv.org/pdf/2602.13171). With cyclic factors U,V,W (ordinary output transposed), put M_i=U_i V_i W_i. A physical basis change simultaneously conjugates all M_i, and compensating factor scalings cancel. Therefore tr(M_i M_j) is invariant up to term relabeling. At zero-based slots (0,59) for Lille 336 and (0,11) for Lille 720 it equals 1/2. Integral factors would give integer traces. This excludes conversion by those changes of basis and term rescalings. It does not exclude other constructions or establish priority for the general technique.
- Searches covered the public literature and full-text arXiv results for rational families, field descent, integer lifting, block algorithms, and signed schemes, plus public repositories and catalogue entries. No earlier matching 48-call integer recurrence or explicit signed 336 was identified. A prior unpublished result, an unindexed publication, or a differently formulated equivalent method could exist. The checks concern the specified formulas, not all auxiliary claims in the six research branches.

## Reproduction

Run in this directory with Python 3.10+ and NumPy, with assertions enabled. The Lille and catalogue checks need curl and internet access. They request public data only. No script writes to the research files.

~~~sh
python3 -B check_local.py
python3 -B check_lille.py
python3 -B check_catalogues.py
~~~

Compare stdout to local.log, lille.log and catalogues.log respectively. The local checker pins eight inputs by SHA-256. The public checkers pin the relevant files or repository revisions. A changed input requires review.

### Square certificates

Run `python3 -B check_squares.py` with a C++20 compiler supporting
`__int128`. The script compiles the [integer checker](../../astra-research/branches/astra-E/integral-square/check.cpp)
in a temporary directory, validates the SHA-256 digests and checks all
ordered coefficients of the eight archived formulas against matrix
multiplication. Compare stdout with [squares.log](squares.log). These
checks do not validate arithmetic costs or establish a minimum rank.

Run `shasum -a 256 -c SHA256SUMS` here to check the audit files.
[external-inputs.sha256](external-inputs.sha256) separately identifies
third-party inputs used in the broader research snapshot by their
repository-relative paths. Those downloads are excluded from this archive.
