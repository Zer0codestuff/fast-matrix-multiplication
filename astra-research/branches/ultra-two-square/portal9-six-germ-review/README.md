# The 144-branch local scheme at a 153-product six-square portal

**Result.** At the attached ordinary 6 × 6 matrix-multiplication formula, the completed local ring of the ordered 153-product Brent scheme, with the two per-product reciprocal scalar gauges fixed, is

\[
 \mathbb Q[[p_1,\ldots,p_{105},x_0,\ldots,x_{59}]]/(x_i x_j : \{i,j\}\in E).
\]

`graph-and-faces.json` gives the labeled 36-edge graph `E` and all 144 maximal independent sets. The local scheme is reduced. Each formal branch is smooth. The multiplicities of branch dimensions 147 through 155 are `1,8,25,40,36,20,9,4,1`. In particular the dimension is **155**, the tangent dimension is **165**, and there is exactly one dimension-155 formal branch. These statements also hold after characteristic-zero field extension. This is not a classification of the global 153-product scheme or the first use of geometric methods for Brent equations. **No 152-product algorithm is claimed.**

## Reproduction

Run in this directory with Python 3 and a C++17 compiler (no Python packages or network):

```sh
set -o pipefail
shasum -a 256 -c SHA256SUMS
python3 -B verify.py | cmp - expected.json
```

The compiler is invoked in a temporary directory. The result checks the entire 12-parameter Laurent identity, the source formula, exact tangent independence, the modular Jacobian and augmented quadratic ranks, all labeled maximal faces, the symbolic common-ray requirements, and a dense independent cleared-integer Brent replay for one specialization on every face. The two exact identity counts are 17,496,000 Laurent coefficient positions and 6,718,464 face-specialization equations. The symbolic checks, not the finite specialization count, certify every branch. See [Proof](PROOF.md).

## Data and provenance

- `stock.fmm.gz`: pinned original six-square tape. The verifier checks the unit shear from this tape slot by slot.
- `portal9.fmm.gz`: 153-term integral tape in cyclic coefficient order. It is the unit elementary shared-ray shear (zero-based oriented shear 9 on bank 0, terms 128 and 31) of the pinned Moosbauer–Poole seed, not a new scalar count.
- `twelve-chart.json.gz`: 12-parameter cleared numerator, each entry labeled by exponent vector, term number, bank and linear-coordinate index. The verifier derives the tangent directions directly from this tape. Discovery used exact Taylor lifting with sparse Jacobian reduction and a bounded Laurent-denominator guess; the final certificate does not assume the guess or the success of the discovery process.
- `graph-and-faces.json`: proposed obstruction graph; the verifier independently reconstructs its maximal independent sets and proves the graph by the chart and rank sandwich. The graph is not accepted on trust.
- `base.py`, `obstruct.cpp`, `verify.py`: exact parser, finite-field sparse elimination, Laurent verification and combinatorial checks. `expected.json`: reproducible result. `SHA256SUMS`: manifest.

This is scoped local research. The public 153-product construction is from [Moosbauer and Poole, 2025](https://arxiv.org/abs/2502.04514); the [Sedoglavic catalog entry](https://fmm.univ-lille.fr/6x6x6.html) records the same count. [Li, Bao and Zhang, 2025](https://doi.org/10.1016/j.laa.2024.12.011) study local dimension bounds and Jacobian ranks; [Li, Wang and Hu, 2026](https://arxiv.org/abs/2607.15069) construct parameterized families outside individual physical isotropy orbits. [Perminov, 2026](https://arxiv.org/abs/2611.31155) studies many inequivalent 3 × 3 formulas. The statement here differs in resolving the entire completed ring at one specified ordinary 6 × 6 formula; sources were checked for comparison, not as evidence of priority.
