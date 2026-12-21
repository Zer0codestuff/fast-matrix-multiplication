# The rank exponent of a triply restricted ordinary product

Prescribe arbitrary retained dimensions on the two inputs and
dual output of an ordinary rectangular matrix product. The
[integer profile](profile/PROOF.md) determines the minimum exact
rank over all linear subspaces of those dimensions, up to a
factor N^{o(1)}, where N is the largest physical side. Its value
is zero exactly when the minimum rank is zero.

The lower bound differs from the profile by at most
O((1+log N)^6). The upper uses opposite nested neighborhoods on
the third index, then balanced crops of the chosen pairs. Thus
coordinate restrictions attain the exponent even against
arbitrary oblique subspaces. The profile is a finite optimization
over two degree histograms and integer edge counts. This does
not assert a polynomial-time optimizer for the profile.

The [anisotropic corollary](anisotropic/PROOF.md) gives a closed
rate above the cyclic density boundary. If the three physical
side exponents are a≥b≥c and the smallest positive cyclic margin
is N^{-s+o(1)} for s<c, retain c and reduce a,b by total s,
leveling the larger first. The rate is the ordinary rectangular
exponent of those lengths. For example, (a,b,c,s)=(2,3/2,1,3/4)
gives ordinary shape (11/8,11/8,1) and rank exponent 729/256.

The proofs use [Li's untwisting](https://arxiv.org/html/2611.04175v1),
[Strassen duality](https://ir.cwi.nl/pub/27873/27873.pdf),
and the [known exact rectangular formula](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf).
The corollary also uses the previously proved
[compact-interior book gap](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/4a6179454c56bdbad92ef077305676988100f4a5/results/golden-boundary-restrictions/interior/PROOF.md).
This package does not improve unrestricted ordinary matrix
multiplication rank.

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    for d in profile anisotropic; do
      (cd "$d" && python3 -B verify.py | cmp - verified.json) || exit
    done

The exact checks include conditional-type isomorphisms,
54,042,316 ordered coefficient positions in coordinate crop
fixtures (zeros certified by support), small full graph censuses,
and 4,576 rational majorization comparisons.
