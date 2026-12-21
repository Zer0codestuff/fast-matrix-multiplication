# Exact geometric border ranks at rectangular widths five and seven

Let m,k≥2, a=m+k−1, p=k−1, and D=C(a−1,p). For every field the geometric border rank of ordinary matrix multiplication <m,k,n> is at least na. Moreover equality at na requires BOTH

    (m+k−2) divides n(k−1),            and             n ≥ D.    (1)

Thus failure of either test gives border rank at least na+1. Any permutation of the physical dimensions is allowed before applying this test. In particular <2,2,n> has geometric border rank at least 3n+1 for every odd n. Combining this lower with the existing Laurent formulas gives **geometric border rank exactly 16 for <2,2,5> over every field**, and **exactly 22 for <2,2,7> in characteristic zero and in characteristics other than 2, 3, 5 and 7**. In those four characteristics we obtain [22,23], with the upper from a width-five certificate plus a width-two Strassen formula on disjoint column banks. No conclusion for the even <2,2,n> cases beyond 3n is claimed, and no exact bilinear-rank/count upper bound or new exponent is asserted.

## 1. The determinant before saturation

Set A=K^m⊗K^k, let E have dimension a, and let π:A→E range over all linear maps. In bases let v_ij=π(e_i⊗f_j). The exterior matrix

    F(π): K^m⊗Λ^p E -> K^k⊗Λ^(p+1) E,
          (x_i) -> (Σ_i v_ij∧x_i)_j

is square of order aD. Its determinant is a nonzero scalar times the irreducible boundary-format resultant Δ(π) over any algebraically closed field. Here are details of this standard resultant interpretation, including degree and characteristic.

The incidence π(u⊗v)=0 over the projective choices [u]∈P^(m−1), [v]∈P^(k−1) is a vector bundle cut out by a independent linear conditions on π. Its total space is irreducible of codimension one relative to the space of π. For generic π conditioned to kill a fixed product point, the locus of also killing a second product point has dimension at most one less: fix the second point, add a independent conditions, and vary it in dimension a−1. Also π can be injective on the tangent space modulo the fixed ray, since its dimension is a−1. Thus the incidence projects generically one-to-one, separably, to an irreducible hypersurface. The differential test follows by differentiating π(u⊗v)=0 with π fixed: injectivity on the tangent modulo the ray leaves zero tangent kernel. A general projective line in π meets the resultant with degree a! / [(m−1)!(k−1)!] = aD: on P^1×P^(m−1)×P^(k−1) the a equations have multidegree (1,1,1), so multihomogeneous Bézout gives the coefficient of H0 H1^(m−1) H2^(k−1) in (H0+H1+H2)^a. This general line computes the incidence degree with degree-one projection. Equivalently it is the standard boundary resultant multidegree.

Whenever π kills u⊗v, contract the long slot with u: the short list of k projected vectors has span at most p. Pick a nonzero p-wedge whose support contains that span. This wedge placed on the long vector u gives a nonzero F(π) kernel. Hence Δ divides det F. The latter is nonzero by the reversed evaluation proof: π(e_i⊗f_j)=e_(i+j), and dual interpolation on a distinct nodes isolates each p-subset of evaluation forms by a polynomial of degree p vanishing there, leaving its m-node complementary Vandermonde basis. The two degrees are both aD, so det F is Δ up to a nonzero scalar.

For the full matrix multiplication tensor the unused n wire makes the flattened determinant ±Δ(π)^n up to a nonzero field scalar. Each simple term has exterior rank at most D; this proves the baseline na by closure.

## 2. Two degrees for the two Plücker factors

Let w(v):Λ^p E→Λ^(p+1)E be wedge by v. Away from v=0 its image is v∧Λ^p E; its row space is the dual of Λ^p(E/Kv). Write

    dL=C(a−2,p),     dR=C(a−2,p−1),      D=dL+dR.

The rank-one compound Λ^D w(v) admits polynomial factors L(v)⊗R(v), homogeneous of degrees dL and dR respectively. To see this without a choice of denominators, on v_0≠0 take the quotient basis given by e_1,…,e_(a−1), with dual representatives ψ_i=e_i*−(v_i/v_0)e_0*. The local factorization is the total wedge of the columns v∧e_S, multiplied by the total wedge of the rows ψ_S, over p-subsets S of 1,…,a−1. Expressing the chart-zero quotient basis in the chart-i quotient basis has determinant ±v_0/v_i, so its p-th exterior determinant is that ratio to power C(a−2,p−1)=dR. It follows that the column wedge divided by v_0^dR, and the row wedge multiplied by v_0^dR, agree up to consistent constant wedge signs on all charts. This gives homogeneous degrees D−dR and dR. Each rational polynomial expression is regular on every v_i≠0. Since a≥3 and each chart expression can only have a pole along its own coordinate, their common rational expression has no denominator in the polynomial ring. The original compound identity on a dense chart fixes the product signs. This argument works in every characteristic.

Suppose the full multiplication tensor had geometric border rank na. Take a Laurent certificate of na slots over the fraction field of a complete valuation ring with algebraically closed residue. Over the fraction field the projected exterior operator factors through the direct sum of na rank-D slot images. Its full determinant therefore splits via the ordinary square determinant of that factorization, as

    P(π) Q(π),    deg(P)=na·dL,     deg(Q)=na·dR.

Explicitly wedge all left compounds L(π(a_i)) with their fixed output factors, and all right compounds R(π(a_i)) with their fixed input factors. No degree in π comes from the two remaining physical factors. This is Cauchy–Binet at a saturated total slot rank, without division by a factorial; it can first be checked where every v_i is nonzero, then holds polynomially.

The least coefficient valuations of nonzero Laurent polynomials add under multiplication. Normalize each factor by its own least valuation, and reduce coefficients. The reduced nonzero factors have the same homogeneous degrees and product a nonzero scalar times Δ^n. Irreducibility implies that each degree is a multiple of aD. Hence D divides n·dR, equivalent to (a−1) dividing np. No regular limit of the na-slot chart itself is assumed.

## 3. Individual term vanishing survives the degeneration

Choose any slot with primitive, nonzero first vector over the valuation ring. Such normalization just reallocates a uniformizer power to another factor, and no zero slot is possible in a saturated invertible exterior determinant. Write u for the nonzero limiting first vector. The left polynomial vanishes to at least degree dL in the a coordinates π(a_i), because its slot compound is homogeneous of degree dL in that vector. This statement survives normalized reduction of the polynomial even if other slot entries have poles. Indeed change the A basis by a valuation-ring invertible matrix taking its first axis to the primitive a_i. The ideal becomes the fixed monomial ideal generated by the first π column, to power dL. Membership over the fraction field is precisely the vanishing of those monomial coefficients of first-column degree below dL. It persists under dividing by a uniformizer power and then reducing. The basis change reduces invertibly, returning the condition π(u)=0.

If u is not decomposable in K^m⊗K^k, a generic map killing u kills no product point: each product point is independent from u, adding a conditions compared to a−1 parameter dimensions. Then Δ is nonzero generically there, contradicting the vanishing of its positive power. If u is decomposable, use physical bases making it e_0⊗f_0. The order of Δ along this fixed linear condition is exactly one. For clarity an explicit witness of a transverse linear term follows.

Use a label basis for E with two node sets S0 and H of sizes p and m. In E-coordinate h set the entries of π to the rank-one table u_h⊗g_h (long and short evaluation vectors). For h∈S0 choose g_h killing f_0, for h∈H choose u_h killing e_0. Choose all other coordinates generically: every k short vectors are independent, and every m long vectors except the all-H tuple are independent; the H tuple spans the full e_0-annihilating hyperplane. These conditions follow from the minors with a supported matching, and hold simultaneously. In the transpose of F, contracting the short slot by a vector killing the p forms on a subset S and then removing the wedge node h isolates just u_h on S. Thus the image contains the full long component for each S≠S0, and the e_0-annihilating hyperplane on S0. Nothing can hit the missing e_0 direction on S0, since the only nodes that can be removed to yield S0 belong to H. The actual right kernel of F is therefore the one line e_0⊗e_(S0).

For h∈H let the transpose domain use the short vector f_0 and wedge S0∪{h}. As all g_s(f_0)=0 for s∈S0, its image is ±g_h(f_0) u_h on S0. All those scalars are nonzero (every k short nodes independent). A nonzero relation of the m members gives an actual transpose kernel vector with a nonzero coordinate at some h∈H. Perturb π(e_0⊗f_0) in that E-coordinate h; the derivative of F maps its right kernel nontrivially against the transpose kernel. A square corank-one determinant has nonzero derivative precisely in this situation, by its adjugate or a unit minor and Schur complement. This verifies a transverse first-order term of Δ.

The left normalized special factor is a scalar times Δ^e with e=n dL/D. Its order condition along π(u)=0 forces e≥dL. Since dL>0, n≥D. This proves the second condition in (1).

## 4. Prior art and scope

[Landsberg–Ottaviani, ToC 2015 §3](https://theoryofcomputing.org/articles/v011a011/v011a011.pdf) give the polynomial interpolation and exterior matrix precursor. [Gel'fand–Kapranov–Zelevinsky, Discriminants, Resultants and Multidimensional Determinants, Chapter 14 §3](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/gelkapzel.pdf) give the boundary resultant, and [Dionisi–Ottaviani](https://doi.org/10.1016/S0021-8693(02)00537-9) give a different multiplicative theorem for convolution of boundary tensors. Here the factors concern the two determinant lines of *saturated simple exterior contributions* of an arbitrary geometric border certificate. This is not an assertion of novelty for resultants, Cauchy–Binet, or the basic projected rank test.

[Landsberg–Ryder, §3](https://arxiv.org/pdf/1509.08323) give 3n≤BR(<2,2,n>)≤3n+ceil(n/7) and identify the hoped-for 3n+1 upper. [Conner–Harper–Landsberg, Theorem 1.4 and following text](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/new-lower-bounds-for-matrix-multiplication-and-operatorname-det3/170334CE1BE6A9604BD4D941258326F3) establish n=3 and cite the existing upper 3n+1 through n=7; [Smirnov's n=7 length-22 formula](https://www.mathnet.ru/eng/zvmmf10181) is primary. [Alekseev's n=5 paper](https://www.mathnet.ru/eng/uzku1262) recalls a 16-term approximate upper while proving the distinct exact-rank lower 17. The exact coefficient fields for the matching uppers are recorded below. The 2025–2026 arXiv, GitHub and December primary gate also checked [Doležálek–Michałek](https://arxiv.org/abs/2602.12762), [the September beyond-apolarity paper](https://arxiv.org/abs/2609.12121), [Fan–Wang’s December exact rank of the one-layer boundary](https://arxiv.org/abs/2612.09548), and [the exact rectangular exponent](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf). No matching all-odd geometric statement was located in these sources. In regimes where prior geometric bounds already exceed na, (1) is not an improved rank bound.

The exact local replay verifies the saturated compound factor formula in diverse small charts and checks the one-erasure determinant derivative in prime-field fixtures. The proof is symbolic, including positive characteristic and Laurent specialization. The independently reviewed arguments and expanded identities are included below as a standalone reproduction.

## 5. Existing Laurent uppers and exact replay

This replays existing Smirnov coefficient witnesses, not new upper bounds. The theorem above gives the two all-field geometric lower bounds. With these existing Laurent uppers:

- <2,2,5> has geometric border rank exactly 16 over **every field**. Its full Laurent certificate is integral with leading coefficient the ordinary tensor exactly. Coefficient specialization is valid in every characteristic, including 2.
- <2,2,7> has geometric border rank exactly 22 over characteristic zero and over all characteristics other than 2,3,5,7. The checked denominator least common multiple is 151200=2^5·3^3·5^2·7. We do not infer an upper in the four excluded characteristics.

[Smirnov 2013](https://www.mathnet.ru/eng/zvmmf9955) and [Smirnov 2015, n=7](https://www.mathnet.ru/eng/zvmmf10181) are the primary antecedents; [Alekseev 2014](https://www.mathnet.ru/eng/uzku1262) also recalls the arbitrary-field n=5 approximate upper. The coefficient data are exact copies of the already saved orientation-normalized Smirnov terms, with source digests and dataset names preserved. Unrelated optimization metadata are excluded. The verifier directly expands all Laurent degrees and checks the complete ordinary Brent tensor. None of these data claim a new ordinary scalar-product count.

Run both checks from this directory:

```sh
set -o pipefail
shasum -a 256 -c SHA256SUMS
python3 -B verify_lower.py | cmp - lower-verified.json
python3 -B verify_uppers.py | cmp - uppers-verified.json
```

The first replay checks 600 compound-factor minors and 18 transverse determinant charts. The second expands all negative and zero coefficients and checks all 400 and 784 ordered tensor positions, respectively. For provenance, the immutable reviewed lower and upper manifests have SHA-256 032db289b40e07dd61cf2b9f4a1a26003dda332bb51713126a59752960360fa6 and 1cf3cce5f22dce33603a67054f85b3f7bc7fe4bb4a06660576ec8bd536eeedd3. The scripts and coefficient data below are unchanged from those manifests.
