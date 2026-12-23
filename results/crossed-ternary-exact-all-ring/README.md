# Full ternary crossing is exact over the integers

23 December 2026. Put a width-three equality pair on every edge of the ordinary four-cycle $ABCD$. With independent local linear maps, it **exactly** produces the two width-three equality pairs on $AC$ and $BD$, over the integers and hence over every commutative ring. No Laurent limit, root, denominator, or returned tensor is used. This is the saturated ternary target, not two width-two targets on ternary channels.

At the same widths an exact **nonnegative** real chart does not exist: the preceding saturated-rectangle law requires a perfect-square common width. The earlier order-three positive integral tape is therefore genuinely necessary for that restricted sign model, but the unrestricted exact order is zero. Equal width two still does not work exactly, even allowing signs. This settles the first nonsquare width beyond that binary case and disproves perfect-square necessity for signed exact conversion. It makes no claim about ordinary scalar multiplication rank or arbitrary nonsquare widths.

## 1. Literal signed tape

Each row lists the nonzero (flat raw position, coefficient) pairs in one $3\times3$ site matrix. Sites are in cyclic order; raw row is the preceding edge coordinate, column the following edge coordinate; index $3i+j$ is zero-based.

| Site | Physical output 0 | Physical output 1 | Physical output 2 |
|---|---|---|---|
| A | (1:+,3:+) | (2:+,6:+) | (4:+,5:+,8:+) |
| B | (1:+,3:+) | (2:+,7:+) | (0:+,5:+,8:-) |
| C | (0:+,7:+) | (0:+,5:+) | (2:-,4:+,6:-) |
| D | (0:+,7:-,8:+) | (4:+,6:+) | (2:+,3:+) |

For a fixed physical output $(a,b,c,d)$, sum the 81 hidden-path products around the cycle. The nine desired slots $(a,b,a,b)$ get exactly one term, with coefficient $+1$. The eight other slots receiving any terms are
```
0010  0021  0220  1122  1202  1220  2110  2201
```
and each gets one $+1$ and one $-1$. The other 64 output slots get no terms. Thus the literal constant tape has 28 nonzero entries, four negative, and produces the whole target including every zero. The exhaustive integer replay verifies the identity independently using both matrix products and the literal raw-edge index formula. Specialization makes sense over every ring, including characteristic two; it uses only the equality wires and integer coefficients $0,\pm1$.

## 2. Exact cactus consequence

Tensor the preceding tape independently across labels to get a uniform exact crossing for every width $q=3^k s^2$, with $k\ge0$, $s\ge1$: width $3^k$ is the independent product of $k$ copies, and width $s^2$ uses two $s$-digits routed in opposite directions edge-disjointly per demand digit. Now fix one such $q>1$, a cactus source with all edge widths powers of $q$, and any pair-wire target on the same vertices with all demand widths powers of $q$. Over every nonzero commutative ring, an exact native conversion exists **if and only if** all cut-product demands fit. Necessity follows by reduction to any residue field and ordinary flattening rank.

Here is the integral upper construction. Treat the exponents of $q$ as integer capacities and demands. Project each demand to its route through the block-cut tree, retaining its two attachment sites for each traversed block. Each block's local demands satisfy the block cuts: deleting the block edges lets one lift a chosen block cut by attaching whole remaining components, with exactly the same supply and projected demands across the cut. For a bridge this directly supplies the needed labels. For a cycle block, double capacities and demands; all degrees of the supply-plus-demand integer multigraph are now even. Apply the integral Eulerian [Okamura–Seymour theorem](https://doi.org/10.1016/S0095-8956(81)80012-3) on the cycle, then divide the path fluxes by two. Each demand pair has two simple arcs. Route integer portions coordinatewise. Any remainder supplies one undivided demand digit, with half on each complementary arc, sharing $1/2$ of each physical edge. If there are $h$ such remainders, at least $\lceil h/2\rceil$ common whole layers remain. Pair any remainders arbitrarily. A nonalternating pair, including shared endpoints, routes along disjoint arcs in one layer. An alternating pair uses the preceding four-cycle tape on its four arcs; the intermediate sites pass each raw index unchanged. Any last singleton uses one path. Compose through a cut vertex by equality on the two ports of the corresponding through-label, separately per demand digit. The block-cut tree gives exactly one assignment for each through-label between its ends. This is an exact integral contraction with no specialization. This improves the previously certified order-three-per-crossing all-ring construction to **order zero** for this family.

The prior nonnegative exact cactus obstruction still applies on odd tight pairs at common base three, even after finite nonnegative pair-wire graph returns. No conclusion that all bases or all planar graphs admit this construction follows.

## 3. Prior art and reproducibility

Search and recheck (23 December 2026): arXiv, GitHub, and 2025–26 preprints for unrestricted four-cycle/qutrit cross-distribution, saturated two-pair restrictions, and exact independent pair rerouting. [Meignant–Grosshans–Markham, §5 and Appendix A](https://arxiv.org/html/2104.04745) rules out width-two exact crossing over $\mathbb C$ and uses ternary links for **binary** outputs. [Bernardi–De Lazzari–Gesmundo](https://arxiv.org/abs/2101.03148) gives geometric tensor-network tools and the binary obstruction. [Klingler–Netzer–de las Cuevas](https://quantum-journal.org/papers/q-2025-02-26-1649/) gives general nonnegative border gaps. [Xu's December five-site separation, v2 §3](https://certxiv.org/abs/certxiv:2612.00137v2) treats calibrated/asymptotic conversion costs; the latter do not supply a literal saturated prescribed-width signed chart. [Guo, Cheng, Rebentrost and Pan, §3 and Appendix S2.2](https://arxiv.org/html/2612.15446v1) use a two-term **binary** signed crossing identity to branch between contractions; that is distinct from one prescribed four-cycle with all four native widths and both crossed target widths equal to three. The closest same-format comparison is this project's [order-three nonnegative ternary tape](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/main/results/crossed-ternary-cactus-cut-law). No matching unrestricted exact ternary tape was found in the checked sources. This is a finite graph-tensor result, not a scalar-product-count or exponent improvement.

Read-only replay:
```sh
set -e -o pipefail
shasum -a 256 -c SHA256SUMS
python3 -B verify.py | cmp - verified.json
```
