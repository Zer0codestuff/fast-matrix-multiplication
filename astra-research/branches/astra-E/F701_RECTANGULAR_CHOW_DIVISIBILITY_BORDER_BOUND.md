# F701. A divisibility lower bound for rectangular matrix multiplication

Private candidate for independent audit / checked prior-art comparison. No publication. This proof generalizes the odd-width result F687/F688. It concerns full, unmasked **geometric border rank**, not an algorithm, exact equality in general, or an asymptotic exponent.

**Theorem.** For any field, work over its algebraic closure. Let a,b≥2, t≥1, and q=a+b−1. Then
```
Rbar(<a,b,t>) >= q t.
If (a+b−2) does not divide t(a−1), then Rbar(<a,b,t>) >= q t + 1.
```
Equivalently equality with the first bound needs (a+b−2)/gcd(a−1,b−1) to divide t. The condition is symmetric in a,b. One can apply any permutation of the dimensions. For a=b this recovers/improves the ordinary projected-Koszul baseline by one at every odd t, including F688 for a=b=2. For a=2 it forbids the baseline unless b divides t. E.g., <2,3,4>, <2,3,5>, <2,3,7> give 17,21,29; <2,4,5> gives 26. These numbers must be compared separately with other existing bounds before claiming a new numerical value.

## 1. Square exterior map on a Grassmannian of projections

Use A=K^a⊗K^b, B=(K^b)^*⊗K^t, C=(K^a)^*⊗(K^t)^*, up to arbitrary choices of dual orientation; in coordinates T=sum e_{ij}⊗f_{jk}⊗g_{ik}. Let G be the Grassmannian of q-dimensional quotients of A, with universal quotient Q of rank q and det Q=O_G(1). Set p=a−1, δ=binom(q−1,p). The projected Koszul map is
  K_T: B^*⊗Λ^p Q -> C⊗Λ^(p+1) Q,
sending the rank-one term alpha⊗beta⊗gamma to (gamma⊗ (pi(alpha) wedge -)) composed with contraction by beta. It has equal source and target dimensions:
  b t binom(q,p) = a t binom(q,p+1) = q t δ.
Each rank-one term has map rank at most δ. The determinant, after fixing scalar trivializations of constant vector-space determinants, is a section of O_G(tδ):
  deg det(target) = a t binom(q−1,p)=atδ,
  deg det(source) = b t binom(q−1,p−1)=ptδ.
For the matrix multiplication tensor this map is, up to permutations, t copies of the projection of <a,b,1>, since the long index is carried by an identity.

## 2. Determinant at t=1 is the reduced Chow form

Consider the irreducible incidence divisor D in G where the projective kernel of A→Q meets the rank-one Segre X=P^{a-1}×P^{b-1} in P(A). Indeed the incidence variety {(z,Q):z∈X, z in ker(A→Q)} is a Grassmannian bundle over X, irreducible; the divisor is the ordinary Chow divisor of X (codim of the kernel is dim X +1). Its Plücker class is δ O_G(1): degree of X is binom(a+b−2,a−1). For a direct check, intersect X by a+b−2 sections L_i(x)M_i(y) with general linear forms in the two factors. At a common zero exactly a−1 x-factors and b−1 y-factors vanish, giving δ distinct transverse points. These cuts specify a projective complementary L_+ in P(A); a general L_- two vector dimensions smaller avoiding and separating the finite points gives a Grassmannian line of kernels between L_- and L_+, intersecting the Chow divisor simply in the δ selected kernels. All statements apply over an arbitrary algebraically closed field; for transversality each of the vanishing linear forms in a product has nonzero other factor and the selected linear forms in each factor have independent differentials. These facts also show the Chow incidence generically has one reduced point; equivalently use the standard Chow-form construction.

At any Q with such a rank-one kernel direction, change bases of the a- and b-dimensional spaces so that that direction is e_11. In the first B-input slice, only a−1 projected vectors pi(e_i1) for i≥2 can contribute; take a nonzero p-fold wedge spanning a p-plane that contains all of these vectors. Then the Koszul image of f_1^*⊗that wedge vanishes. Therefore the determinant section for t=1 vanishes on D.

**Nonvanishing, all characteristics (no black-box resultant required).** A quotient pi:A→Q gives q bilinear sections of O_X(1,1), by viewing Q^*⊂A^*. Choose pi(e_ij)=z_(i+j) with indices starting at zero; these sections are coefficients of the product of two nonzero polynomials and have no common zero on X. Their Koszul complex, with j-th term Λ^j Q^*⊗O_X(-j,-j), is exact: near any point at least one section is a unit in a trivialization, and contraction by that unit gives the standard homotopy. Twist by O_X(b,-1). The only terms with nonzero cohomology are j=b and j=b−1, both in cohomological degree b−1:
  j=b:   O_X(0,-b-1), H^(b−1) dimension b;
  j=b−1: O_X(1,-b),   H^(b−1) dimension a.
All j≤b−2 have acyclic second factor (−b<−j−1<0), and all j≥b+1 but ≤q have acyclic first factor (−a<b−j<0). The sole possible differential between those two cohomology terms is therefore an isomorphism by exact hypercohomology. Indeed under Serre duality it is the K_T map above for t=1: multiplication by y_j from H^(b−1)(O(-b−1)) to H^(b−1)(O(-b)) picks its j-th coordinate, multiplication by x_i on H^0(O(0)) inserts the i-th basis vector of H^0(O(1)), and the exterior differential contracts z with Λ^j Q^*, which corresponds under Λ^j Q^*=Λ^(q-j)Q⊗det Q^* to exterior multiplication by z, up to a common sign. The projective-space line bundle cohomology formula and Serre dual multiplication hold in all characteristics.

The determinant is thus nonzero, vanishes on the reduced irreducible divisor D, and has the same Plücker class as D. The remaining effective divisor would have class zero and is empty (projectivity and Pic(G)=Z[O(1)]). So its divisor is exactly D. At t the determinant is the t-th power of this Chow form, up to a nonzero scalar, with divisor tD. Nonvanishing already gives the first lower bound.

## 3. Saturation forces an impossible divisor split

If a tensor of the indicated format has an exact rank decomposition of length r=qt, then on the open G° where every projected first factor u_i is nonzero, K factors as E→H→F, with
  H= ⊕_(i=1)^r Λ^p(Q/O u_i), rank q t δ.
The first map uses the beta_i contraction followed by quotient; the second wedges by u_i and multiplies by gamma_i. The section u_i (from a fixed first vector in A) gives a nowhere vanishing copy of O on G°, so det(Q/Ou_i)=det Q. The determinant section of the first map has degree
  r binom(q−2,p−1) − ptδ = tδ p/(q−1).
The second map's determinant has degree tδ(q−1−p)/(q−1). Both integers. The locus of Q killing any fixed nonzero first vector has codimension q≥3 in G. Thus the sections of these line bundles extend over G: regular sections on a normal smooth variety extend across codimension at least two. Their product is det K everywhere. For rank decompositions with zero summands det K is already zero; or use density of all first factors nonzero in the r-term parameter space.

The cone of products of two such global sections, plus zero, is Zariski closed, since the nonzero projective product is the image of the product of two projective spaces under multiplication of sections on the integral variety G (everywhere defined). The section-valued map T↦det K_T is polynomial. Hence the same factored determinant condition holds for geometric border rank≤qt, with no bounded normalizing inverse or factorization assumptions.

For M, each nonzero factor section must have zero divisor supported on D, since the product's divisor is tD. Thus the first factor has divisor jD for some integer j, and its degree must equal jδ. But the exact degree found above is tδ(a−1)/(a+b−2). If t(a−1)/(a+b−2) is not an integer, this is impossible.

## 4. Scope and prior checks

- The projected Koszul matrix and its relation to the boundary-format resultant/Chow form are classical ideas. Sources to distinguish: Landsberg–Ottaviani arXiv:1112.6007 and Landsberg–Michałek arXiv:1608.07486 (first rank bound and border substitution); standard boundary-format hyperdeterminants/Chow forms (GKZ). The proposed new step is the necessary **division into the two prescribed degrees at saturated secant rank**, then the integral multiplicity obstruction. A focused search did not surface a prior statement of this divisibility restriction, not a proof of absolute priority.
- For <2,2,t> odd, matches Smirnov upper 16/22 over C at t=5/7 (F687, F688 and independently A1553). Existing t=3=10 and t=1=4 remain known. Other lower bounds and newer literature may dominate individual F701 values. This theorem alone neither closes <2,2,4> nor grows the leading coefficient beyond q.
