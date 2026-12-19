# Positive characteristic

The generic incidence theorem and resulting rectangular reconstruction hold over the algebraic closure of a field of **any characteristic**. The previously stated characteristic-zero version is convenient for rational arithmetic and its particular choice of the constant two in the rank condenser.

For the incidence theorem, the quotient, conic and tangent proof uses only linear independence, the ideal of a projective point, and the proper finite fiber argument. Smooth conics and the required generic point configurations exist in characteristic two as well. If the base field is finite, generic means a nonempty Zariski-open locus over its algebraic closure, not that every instance over a small field works. The Koszul rank bound and the fixed three-dimensional exterior map need no sign division. The witness for the two direct sums works unchanged.

For the algorithm, use \(\zeta^i z\) instead of \(2^i z\) in the folded determinant, treating \(\zeta\) as a second indeterminate. The leading-term Vandermonde is a nonzero polynomial in every characteristic because the distinct powers of \(\zeta\) remain distinct. The determinant has degree \(O(mp)\) in \(z\) and \(O(m^2p)\) in \(\zeta\), where \(p\) here is the row count of \(N\), not the characteristic. Its coefficient family is polynomial in size and can be determined symbolically. The rest of the finite bivariate algebraic solve is the same. Alternatively use a sufficiently large extension field and choose a scalar with enough distinct powers to use the one-parameter determinant.

The [binary extension replay](binary-extension.json) reconstructs rank 15 over \(\mathbb F_{16}\) and rank 21 over \(\mathbb F_{32}\), from only the observed three slices. This checks 1,146 coefficients in exact characteristic-two arithmetic. It uses exhaustive finite projective scan rather than the symbolic condenser. No small-field worst-case guarantee is claimed.

    python3 -B binary_extension.py
