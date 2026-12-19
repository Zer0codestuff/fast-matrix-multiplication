# The transitive-exponent classification also holds over every characteristic-zero field

The proof in [transitive.md](transitive.md) was stated over C. Neither its
liminf nor its limsup changes over **Q, R, or any characteristic-zero
field K**. No assertion about unrestricted integral tensor rank is made.

For the lower bound extend any finite stable scheme to an algebraic
closure of K and use the same complete reducibility argument. Exact
unrestricted ranks of an integer matrix tensor over algebraically closed
characteristic-zero fields coincide: for a fixed proposed length, the
Brent equations are finitely many polynomial equations over Q, so having
a solution is equivalent to the corresponding ideal being proper, hence
to having a solution over the algebraic closure of Q. Field extension
preserves properness. This justifies using the same closed-field pointwise
lower bound and rectangular exponent.

For the upper family select q=2^k. A rational basis for the entire
regular module of AGL(1,q) avoids multiplicative roots of unity. Write
the n group elements as (a,b), a nonzero and b arbitrary in F_q. Use:
* q−1 coordinate indicators e_a(a',b)=[a'=a] (constant in b);
* for each λ,t∈F_q^×, a column
  φ_λ,t(a,b)=[aλ=t] (−1)^Tr(λb), with absolute trace to F2.

For each fixed a these are exactly the q orthogonal additive characters
on b, including the trivial one. The basis matrix has entries 0,±1 and
inverse equal to 1/q times its transpose. Under left translation by (c,d)
the indicators are permuted. The φ columns act by λ↦λ/c times a sign
depending only on λ and (c,d), and t stays unchanged: indeed the translated
function evaluated at (a,b) uses old coordinates (a/c,(b−d)/c).
For the q−1 indicator coordinates run one outer product per coordinate.
For each λ run the same MM(n,q−1,n) algorithm on its t multiplicities.
The group literally permutes the resulting term tensors; the two signs
cancel. For n=q(q−1) this costs (q−1)[n²+R_K(n,q−1,n)] over K.

Finally the unrestricted rectangular exponent over K equals that over C,
even if ranks at individual sizes need not agree. For a fixed finite
closed-field scheme over the algebraic closure of Q choose a number field
of degree D containing its finitely many coefficients. Tensor-power it
there. To express its ordered products over Q use a fixed basis for this
number field: each scalar product of extension-valued linear forms needs
at most D² rational products, **once per product of the powered scheme**,
not once at every recursion level. Project to the rational coordinate of
1 (or any rational functional taking 1 to 1). The overhead D² is
independent of the power. The usual crop/pad argument gives the same
rectangular exponent over Q. Any characteristic-zero K admits those
rational schemes, and extension to its algebraic closure supplies the
matching lower bound. This transfers the exponent theorem, not an
unproved field-independence statement about all finite exact ranks.

A concrete rational witness is in `affine12_test.py`: for q=4 the regular
group acts transitively on the 12 inner coordinates. With two outer rows
and columns, three scalar sectors cost 12 products. Three copies of a
2×3 by 3×2 algorithm cost 3(7+4)=33 products. Total **45**, below the
full-cycle barrier **48**. The first and third factors have integer
coefficients and all weights may share a denominator of 4; the verifier
checks all 2,304 coefficients and the induced exact term permutation for
all 12 group elements. It consequently works over every field of odd or
zero characteristic for this fixed example. This is a transitive
symmetry contrast, not an unrestricted rank record.
