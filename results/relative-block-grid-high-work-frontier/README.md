# A sharp blockwise relative-accuracy law for matrix multiplication

The choice of output accuracy changes the unrounded nonlinear work required by matrix multiplication, even if discrete decisions are computationally free. For exact real-word inputs allowing arbitrary cancellation and a finite tree of finite-valued oracle decisions, we establish a complete interpolation between whole-output normwise, rowwise, blockwise and componentwise true-output relative accuracy on square products.

**The measure is unrounded multiplications and divisions.** All affine arithmetic and finite digital observation processing are free. An observation can itself evaluate a complicated expression or be an arbitrary measurable finite-valued oracle, but it never returns an unrounded continuous word, and the complete discrete history tree at each fixed size and seed is finite. This is a deliberately idealized mathematical model, not an actual runtime or finite-IEEE claim.

## Exact high-work theorem

Partition the output into R nonempty row groups and C nonempty column groups. On every Cartesian block require relative error at most a fixed epsilon<1 with respect to the norm of the **true block product**, simultaneously. Norms may differ across blocks. Let k be the original inner length.

- Upper: an ordinary exact R by k by C matrix multiplication suffices for **all** blocks, with comparison-based selection and affine reconstruction. The free comparisons need expressions with at most 2k nonlinear products each.
- Lower: when k is at least the smaller group count, any adaptive rational program in the model needs at least a constant times the asymptotic tensor rank of this same rectangular matrix multiplication. Thus regularized high nonlinear complexity equals ordinary asymptotic tensor rank, **unconditionally**. An independent output-size floor extends the equality whenever the rank equals the output flattening rank. For thinner curved shapes outside these regimes we give lower bounds, not a fully matched law.

For a physical square n by n product with R=C=n^p groups, 0<=p<=1, the [exact rectangular exponent](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf) gives the complete high-work exponent

    1 + p + p^2/4.

This numerical formula is conditional on the named recent exact-rank result. The endpoint contrast is sharp: whole-output normwise accuracy costs between n-1 and n high products; true componentwise relative accuracy costs n^(9/4+o(1)) under the exact square exponent. Rowwise relative accuracy costs Theta(n^2). The regularized comparison with ordinary rank does not assume the numerical exponent is known.

The upper is not independent pivot selection in each block. It chooses common finite separable projections on each row group and each column group, giving every nonzero block a scalar anchor from a single smaller matrix product, then quantizes ratios to those anchors via finite comparisons. The lower forces full first-derivative rank by selecting independent logarithmic output scales under arbitrarily severe cancellation; any finite-valued oracle choices freeze to constants.

## Proofs

- [BLOCK-GRID.md](BLOCK-GRID.md): simultaneous separable scalar anchors, arbitrary-norm representative crop, exact regularized high-work law, and the independent outer-product output-size floor.
- [COMPONENTWISE.md](COMPONENTWISE.md): the full componentwise lower, independent log-scale and rank-extraction proof, and the whole-output scalar optimum. This also extends to ordinary fixed-mantissa unbounded-exponent rational-to-code observations with bounded real-transition depth. For square products, if the largest internal mathematical primitive width (or its resident word cap) is n^a, a<1/2, high nonlinear work is still polynomially superquadratic; width o(n^(1/3)) forces the full n^(9/4) high lower. The same small-width regime yields the established cache-traffic order. These numerical work/traffic prices use the named exact rectangular and spectral-contact inputs; we do not claim a matching construction for every intermediate primitive width. The proof uses an abstract forward epoch cover, not a physical reverse or hardware schedule.

The prior numerical literature includes true global output-norm errors and conventional componentwise error bounds scaled by the magnitudes of terms, e.g. [Ozaki splitting](https://arxiv.org/html/2611.03158v1) and [the calibrated GEMM planner](https://arxiv.org/html/2611.38484v1). Those are not the stronger true individual output or true block-output guarantee used here. The specific precision-region and APA comparisons, and the exact theorem dependencies, are in the proofs. No ordinary square exponent improvement, finite-stored-input lower bound, or measured hardware speed is claimed.

## Reproduction

Run `bash replay.sh` here. Both deterministic exact finite-control programs verify the leading-exponent and mixed-jet identities, rational rank and spectral-contact budgets, shared scalar-anchor construction, exact block reconstruction and crop controls. Their output streams must match the pinned JSON bytes. These checks complement the proofs; they do not prove the imported recent results.

Developed and independently checked within the project research team.
