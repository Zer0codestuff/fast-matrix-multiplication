# The private matching tape has a sharp quadratic bound at width three

For k disjoint desired row–column diagonals of contracted width w≥3,
allow arbitrary free corrections *only* on cross-coordinate pairs.
Over characteristic two, any exact ordinary private tape of r
bilinear gates with these target outputs satisfies
```text
  binom{r-k}{2} ≥ k.
```
At width three the bound is sharp for every k: take the smallest
d with (binom d2ge k), use (r=k+d) private gates with signed-ternary
coefficients over every associative unital ring, and bill cross
products as usual. This is a private matching-tape result; it is
not an unconditional tensor-rank lower bound for any complete
matrix multiplication problem.

## Proof of lower bound

Let (W:F^r↠F^k) route to the k target output coordinates, with
kernel K of dimension d=r−k. Surjectivity holds even if the free
corrections mix the target outputs: ordered monomials on a desired
diagonal cannot come from any granted cross-pair. Fix an output
position i and let (D_{ij}) be the w-by-w rank-≤1 dyad of private
gate j projected onto its diagonal row–column input pair. Choose a
lift (alpha_i∈F^r) of the standard target vector e_i. The exact
diagonal coefficient conditions give
```text
 D_{ij}=alpha_{ij} I_w+M_i(k_j)
```
where (k_j∈F^d) consists of the j-th entries of a chosen basis of K
and (M_i) is a w-by-w matrix of linear forms. Indeed subtract
the coefficient vector (alpha_i) at each diagonal channel entry
and zero at off-diagonal channel entries; every remainder belongs
to K. For a fixed 3×3 principal coordinate block of (M_i(k_j)),
rank ≤1 of the corresponding block of (D_{ij}) forces its three
principal 2×2 minors to vanish. Sum these equations over F of
characteristic two: mixed terms linear in α cancel since every
diagonal entry occurs twice, and 3α²=α². Thus
(alpha_{ij}²=Q_i(k_j)), where (Q_i) is a homogeneous quadratic
(sum of the principal 2×2 minors of that block of (M_i)).

Extend scalars to a perfect algebraic closure without changing
the gate count or rank of W. Write (z_j=sqrt{k_j}) entrywise.
The square-root map is additive and multiplicative in characteristic
two, so every vector α_i belongs to the vector space of evaluation
vectors of homogeneous degree-two polynomials on the fixed r
points z_j (take square roots of coefficients of Q_i). This space
contains K: the d squares (z_{j,s}²=k_{j,s}) give precisely its
basis vectors. Its dimension is at most (binom{d+1}{2}), hence
its quotient by K has dimension at most (binom d2). The k
independent vectors (alpha_i mod  K) establish the lower bound.
This does not extend verbatim to border rank, where exact diagonal
coefficient conditions apply only to the specialization.

## Sharp signed width-three construction

Label the k positions by distinct unordered edges of a simple
graph on d vertices (any k edges suffice). For each position i,
associate its two endpoints with lanes 1 and 2 in a fixed order.
The remaining lane is 3. Use d shared singleton gates (P_v),
where the A sum contains endpoint lane v for each position incident
to vertex v, and the B sum has the same inputs with coefficient −1.
Use k private gates (P_i). For position i its own input terms in
P_i are (+A_{i,3}) and (+B_{i,3}). For every other position j
sharing its unique endpoint v with i, include its v-endpoint lane
with coefficient +1 in the A factor and −1 in the B factor.
Disjoint positions are omitted. Return
(P_i-sum_{v∈i}P_v) initially, then cancel all cross monomials.

On diagonal i this gives lane 3 from (P_i) and lanes 1 and 2
from the two subtracted singleton gates. On a different diagonal
the two positions intersect at most one vertex, so the sole
corresponding diagonal if any cancels. On a cross pair, either
at most one source produces the monomial or the contributions
from the private gate and exactly one singleton refer to the
same endpoint and cancel. Distinct positions cannot share two
vertices, so no sum of two identical shared monomials is possible.
All row and column factors, and all final decoding coefficients
after bank corrections, are signed ternary. Every row factor
precedes the column factor. The k+d charged products are thus
attainable given the cross bank. If k is a power of two one need
not equal an exact triangular number: use any k edges in the
smallest graph meeting (binom d2ge k).
