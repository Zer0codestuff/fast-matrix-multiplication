# Generic reconstruction from a rectangular three-slice tensor

**Theorem.** Let \(n\le m<r\), \(2r\le3n\), and \(4r\le5m-2\). Over characteristic zero a generic sum of \(r\) rank-one terms of format \(3\times m\times n\) has exact rank \(r\), is minimally identifiable, and has a deterministic polynomial-time algebraic reconstruction from its three slices. Here polynomial time counts exact field operations with univariate algebraic roots as exact outputs. In particular for even \(n\) and \(\lceil(6n+2)/5\rceil\le m<3n/2\), the method reaches rank **\(3n/2\)** while overcomplete in *both* large modes. It covers a different, substantially higher-rank rectangular regime than our [square three-slice result](../ultra-six-three-slice/README.md).

The decisive new step is a generic extraction guarantee for the column space of one Koszul flattening. The conditions keep the smallest mode fixed at three. They are not covered by the published generic sufficient conditions of [Kothari–Moitra–Wein, Theorem 2.8](https://arxiv.org/pdf/2411.14344#page=16) or the square, four-or-more-slice guarantee of [Koiran](https://arxiv.org/abs/2404.07801). This is a comparison to those theorems, not a global priority claim. No ordinary matrix multiplication scalar-rank bound is improved here.

## 1. The unique observable incidence scheme

Write the tensor as \(\sum_{i=1}^r a_i\otimes b_i\otimes c_i\), with spaces \(A,B,C\) of dimensions \(3,m,n\). After fixing a volume form on \(A\), the first Koszul flattening is the linear map \(A\otimes C^*\to A^*\otimes B\) that sends each term to its skew exterior matrix in the first factor times the rank-one map \(b_i c_i^T\). It has rank at most two per term. Generically it has rank \(2r\), with image

\[
I=\bigoplus_i a_i^\perp\otimes b_i.
\]

For the \(B\)-side directness a witness is given below. For the \(C\)-side use groups of three terms on disjoint two-coordinate blocks. In a block with three independent \(a_i\)'s choose \(c_1=e_1,c_2=e_2,c_3=e_1+e_2\); a relation would require a vector in the intersection of three independent annihilator planes, hence zero. Use two ordinary coordinates for a remaining pair and one for a singleton. This uses exactly \(\lceil2r/3\rceil\) coordinates. Both directness conditions are open and these choices can be made simultaneously with generic \(a_i\)'s. Directness on both sides gives the claimed flattening rank, and therefore the rank lower bound \(r\).

From \(I\) alone form the incidence in \(\mathbb P(A)\times\mathbb P(B)\)

\[
\mathcal Z_I=\{([a],[b]):a^\perp\otimes b\subseteq I\}.
\]

The theorem's main claim is that **this scheme consists of precisely the \(r\) original pairs, and all are simple**, on a nonempty open subset of rank-one parameters.

## 2. A two-bridge witness and its first-order check

Let \(\ell=r-m\). Our hypothesis says \(r\ge5\ell+2\). Choose \(r\) labels comprising \(\ell\) disjoint five-label groups, two bridge labels, and any remaining singletons. Make \(B\) the quotient of the label space by the span of \(\ell\) relation columns \(k_p\). Column \(k_p\) is one on each of group \(p\)'s five coordinates, takes specified nonzero values \(\theta_{1p},\theta_{2p}\) on the bridge coordinates and zero elsewhere. Let \(b_i\) be the quotient images of the coordinate vectors.

Choose the \(a_i\)'s generically with these properties. Each group's five points determines a unique smooth conic \(Q_p\). Conics have no triple intersection, no planted point lies on a conic other than its own, and bridge points are off all conics. Every five-point group spans \(A\). These are nonempty open conditions: choose generic smooth conics meeting pairwise transversely and with no triple intersection, then five generic points on each. Such configurations also witness a nonempty open condition on arbitrary point tuples, in which rational tuples are dense over a characteristic-zero base. Choose the nonzero bridge weights so that for each pair of groups the two rows \(\theta_{jp}Q_p(a_{\mathrm{bridge}\,j})\), \(j=1,2\), are independent on those two columns; the finite forbidden ratios can be avoided.

First the \(B\)-side images are independent. If label-plane vectors \(\lambda_i\in a_i^\perp\) yield zero after tensoring with the \(b_i\), their label array lies in \(A^*\otimes\ker[B]\). On group \(p\) it is a constant covector \(h_p\) annihilating all five points, so is zero. Then the bridge array is also zero.

For a candidate \(([a],[b])\), lift \(b\) to a label vector \(\gamma\), and choose \(\lambda_1,\lambda_2\) spanning \(a^\perp\). The observed membership means that there are covectors \(h_{1p},h_{2p}\) whose hidden label arrays correct \(\lambda_1\otimes\gamma,\lambda_2\otimes\gamma\) into the product of the label planes. Thus on group \(p\) the equations are

\[
\lambda_j(a_i)\gamma_i+h_{jp}(a_i)=0,\qquad j=1,2.
\]

Eliminate \(\gamma_i\). The quadratic \(q_p=\lambda_1h_{2p}-\lambda_2h_{1p}\) vanishes on the five group points, so \(q_p=\rho_pQ_p\). Also \(q_p(a)=0\), hence \(\rho_p\) can be nonzero only for conics through \(a\). There are at most two. The two bridge equations after the same elimination are

\[
\sum_p\theta_{jp}\rho_pQ_p(a_{\mathrm{bridge}\,j})=0,\qquad j=1,2 .
\]

By the choice of bridge weights all \(\rho_p\) vanish. Since \(\lambda_1,\lambda_2\) are independent linear polynomials, \(q_p=0\) implies \(h_{1p}=\kappa_p\lambda_1,\ h_{2p}=\kappa_p\lambda_2\). Adding a relation lift to \(\gamma\) removes all these corrections. It follows \(\gamma_i=0\) unless \(a=a_i\); for \(a=a_i\), \(b\) lies on the single line \(b_i\). This proves the claimed support set at the witness.

For simplicity, consider a first-order deformation at \(([a_i],[b_i])\). Set the base lift to \(e_i\) and the correction covectors to zero by the relation gauge. Differentiate the five-point condition: the derivative quadratic at each group is still a multiple of \(Q_p\). Its value at \(a_i\) is zero, since the base quadratic is identically zero. At most the group of \(i\) can have a nonzero multiple. The two bridge equations force it to zero. Consequently the derivative correction covectors are again a common scalar times \(\lambda_1,\lambda_2\) in each group and can be removed by the infinitesimal gauge. The two derivative equations on label \(i\) now force \(\dot\lambda_j(a_i)=0\). Differentiating \(\lambda_j(a)\cdot a=0\) gives \(\lambda_j(a_i)\cdot\dot a=0\), so the projective tangent of \(a\) is zero. On all other labels at least one original \(\lambda_j(a_h)\) is nonzero and the differentiated equations give \(\dot\gamma_h=0\). The only possible change of \(\gamma_i\) rescales \(b_i\). Hence the scheme has zero tangent space at every witness point, and the points are reduced.

The incidence is projective over the open parameter set on which \(\dim I=2r\). Near the witness its fibers are finite and the projection is finite (proper and quasi-finite). Fiber length on that open set is upper semicontinuous: it is the dimension of a fiber of the corresponding finite pushforward module. At the witness it is \(r\); every nearby planted fiber contains \(r\) distinct original pairs. Thus generic length is exactly \(r\), proving the claim, not just a finite-field sampling statement.

## 3. Deterministic reconstruction without enumerating minors

Compute the observed flattening, its image and an annihilator basis by elimination. In each of the three affine charts of \(\mathbb P(A)\), normalize one coordinate of \(a\) to one. A basis of \(a^\perp\) is linear in the other two coordinates \(x,y\). Evaluating an annihilator basis on its two products with an unknown \(b\) gives a matrix \(N(x,y)\) of size \(p\times m\), \(p=2(3m-2r)\), with affine linear entries. A projective pair exists exactly at rank drop below \(m\).

There is a polynomial-size family of explicit determinants cutting out this rank-drop set, even when there are exponentially many maximal minors. Interpret each column of \(N\) as a univariate polynomial in \(z\) of degree below \(p\), using its row entries as coefficients. Make an \(m\times m\) matrix by evaluating those column polynomials at \(z,2z,4z,\ldots,2^{m-1}z\). Its determinant vanishes identically in \(z\) if and only if the original columns are dependent. Indeed put independent columns into distinct leading degrees by constant column operations; the coefficient on the resulting highest total degree is a nonzero Vandermonde in those powers of two. This determinant has degree at most \(m(p-1)\) in \(z\). Evaluate it at that many plus one distinct integer points. The resulting polynomial-size collection of bivariate determinants of degree at most \(m\) cuts out the rank-drop points exactly. This argument uses characteristic zero; the fixture executable instead enumerates the finite projective plane exactly.

On a generic input this common zero set is finite (and simple for the underlying incidence). Choose a nonzero member \(f\). The collection has no common irreducible curve factor. Deterministically choose a linear combination \(g\) coprime to \(f\) by evaluating successive powers of an integer parameter as combination coefficients. For each factor of \(f\) at most \(L-1\) parameter values are bad if the collection has \(L\) members. Testing bivariate gcds on \(\deg(f)(L-1)+1\) values suffices. Constant nonzero members identify an empty chart immediately. Compute resultants of \(f,g\) in both directions. Each has degree bounded polynomially in \(m\). Candidate pairs of their algebraic roots are filtered by the original rank test and chart restrictions. Standard exact univariate arithmetic, or a zero-dimensional rational univariate representation, suffices; there is no solving an unbounded-variable polynomial system. At each surviving \(a\) take the unique kernel line \(b\). This gives polynomially many field operations and polynomial-size algebraic output.

Finally solve for the \(c_i\)'s by linear algebra on the observed tensor. The \(a_i\otimes b_i\) are independent: for a relation among them, exterior-multiply the first axis by a fixed vector and use directness of the annihilator-plane images. For each \(i\), choose the fixed vector outside its line to see that its own coefficient must be zero. Every rank-\(r\) decomposition must account for the full rank \(2r\) of the flattening, so both of its plane families are direct and its pairs occur in the same \(\mathcal Z_I\). The \(r\) available pairs and the unique last-factor solve establish identifiability.

## Replay

    c++ -O3 -std=c++17 -Wall -Wextra -Werror projective.cpp -o projective.run
    python3 -B examples.py

The [exact replay](results.json) starts from only the observed slices, scans all finite-field projective directions, solves for every recovered factor, and checks all 4,410 tensor coefficients. The five ranks are 15, 18, 21, 27 and 30, each equal to \(3n/2\). The finite-field replay checks correctness of the incidence and reconstruction, not the characteristic-zero genericity argument or the implementation of a general resultant solver. The [one-bridge certificate](ONE-BRIDGE.md) explains the sharp obstruction to asking this one-sided incidence for *only* the original pairs on the immediately adjacent boundary.

[An explicit border-rank certificate](STRONGER-BOUND.md) uses the simple incidence to prove border rank at least 18 for a rational 3-by-14-by-12 tensor whose full Koszul flattening only certifies 17.

[Positive characteristic](CHARACTERISTIC.md) gives the field-independent generic version using a symbolic rank condenser, with independent exact reconstructions over the binary extension fields of orders 16 and 32.
