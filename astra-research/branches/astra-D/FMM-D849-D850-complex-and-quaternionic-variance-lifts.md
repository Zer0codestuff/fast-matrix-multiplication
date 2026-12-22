# D849/D850 — Complex and quaternionic lifts improve the exact-linear variance upper rate

Fix the public real-coefficient 48-product DPS tape. The same coefficient identity is valid over any associative unital real algebra: all coefficients are central real numbers and every multiplication monomial has its left operand from the first input followed by its right operand from the second. In particular use it recursively over \(\mathbb C\) or \(\mathbb H\), embed the desired real matrices, and project the final result to the real part. Let the relative variance parameter of each real leaf multiplication be u; linear arithmetic is exact, with normal-range independent real SR as the concrete instance. With N=4^k and S=‖A‖F‖B‖F, the resulting real output has Frobenius RMS upper bound

| Arithmetic used inside the recursion | Upper divided by uS | Real scalar leaf products, with direct component multiplication |
|---|---:|---:|
| Real, D844 design | \((7/3)^{k/2}\) | \(48^k\) |
| Complex lift | \((11/5)^{k/2}\) | \(4\cdot48^k\) |
| Quaternionic lift | \((19/9)^{k/2}\) | \(16\cdot48^k\) |

These rates trade a constant extra leaf multiplication factor and larger field-valued linear stages for a lower variance growth exponent. **The cost is not the same.** The extra factor occurs only at the scalar leaves of the field-valued recursion, not as 4^k or 16^k. This is an upper comparison for the *real projected output*, no assertion of a sharp lower on that projection or an improvement at small fixed sizes. No hardware precision/throughput claim. Both lifted versions use only exact phase/component permutations, signs and dyadic Walsh basis changes before the given real-coefficient linear maps. The exact-linear assumption matters. Both additions and memory increase; no new real rank at a fixed size is claimed.

## Finite central basis design for β=1,2,4

Use the associative fields/division algebra \(F=\mathbb R,\mathbb C,\mathbb H\) and let β be its real dimension 1,2,4. The phase group is ±1, the four Gaussian units, or the eight quaternion units ±1,±i,±j,±k, respectively. All quaternion products below have the indicated operand order. Use independent uniform monomial matrices (permutations with phase entries) on the three physical axes in the ordinary wrapper “\((R A S^*, S B T^*)\)” with output undo \(R^*\cdot T\). Precede that central monomial choice by an independent exact M: choose I with probability \(2/(\beta d+2)\), or the order-four normalized Walsh matrix H/2 with independent uniform **column phases** otherwise (here d=4). Multiplication by these phases is just a real component sign/permutation. In particular (S^*S=I\) and associativity gives the correct exact output even over quaternions.

For central Hermitian input Grams P,Q of trace one, let \(T_0=\Re\operatorname{tr}(PQ)\in[0,1]\), (e=\sum_j P_{jj}Q_{jj}\). The new M averages e to

    E_M e(MPM*,MQM*) = (β + 2 T0)/(β d+2).

A flat Walsh row has independent phase entries of norm 1/√d. Its diagonal contribution is tr(P)/d; the off-diagonal phase products have conditional zero mean and their pair products vanish unless the unordered pair coincides. Using isotropic real second moments of the phase group, the flat-row average is `tr(P)tr(Q)/d² + (2/(βd²))(T0−e)`. Summing the d rows and mixing with the axial basis eliminates the original e. This proves the claimed finite design without requiring a continuous sampler or an arbitrary unitary design. The cited complex projective design idea is prior [Klappenecker–Rötteler](https://arxiv.org/abs/quant-ph/0502031), [Roy–Scott](https://arxiv.org/abs/quant-ph/0703025); the explicit mixture is verified directly also over the quaternion algebra.

## The variance operator, including the noncommutative case

For general exact real coefficient matrices U,V,W in physical cyclic order, first average the two external monomial matrices. Second moments of their entries give the input-norm gain per term

    (1/(a c)) · tr((S P S*) U*U) · tr((S Q S*) VV*),

with real traces, multiplying by ‖W‖F² before summing. The central P,Q here are sums of the corresponding Gram matrices of the scalar quaternion arrangements at each intra-block position, normalized by the original squared Frobenius norms. External averaging is valid with quaternion operands: the phase covariances of different rows/columns vanish, and the remaining same-entry covariance is a real scalar; real trace is cyclic. Given S, the two outside choices are independent, so each product of squared norms factorizes. Real coefficients U,V commute with quaternion entries in the bilinear identity. Frobenius norm is invariant under quaternion-unitary conjugations and is submultiplicative.

The central monomial conjugation average of the two test linear forms splits into constants, the traceless diagonal space, and the off-diagonal space. The second space has dimension d−1 and invariant bilinear contraction e−1/d; the last has dimension β d(d−1)/2 and contraction T₀−e. Diagonal/permutation symmetry proves the scalar action on the traceless diagonal space. On an individual off-diagonal pair the real component mixing is scalar: in the real case the space is one-dimensional; in the complex case phases and coordinate reversal give rotation plus reflection; in the quaternionic case commuting with both the left and right Q8 actions on a quaternion forces a real scalar. Different off-diagonal pairs are separated by independent centered phases, and permutations equalize them. Thus with \(\Phi=\sum_i\|U_i\|²\|V_i\|²\|W_i\|²\), \(\Psi=\sum_i\|U_iV_i\|²\|W_i\|²\) and the diagonal overlap Ω of D848, the one-step gain before the additional M average is exactly

    Φ/(a c d²)
      + ((Ω−Φ/d)/(a c(d−1))) (e−1/d)
      + ((Ψ−Ω)/(a c βd(d−1)/2)) (T0−e).

Insert the finite basis average of e. The last two coefficients combine into

    ((Ψ−Φ/d)/(a c (d−1)(βd+2)/2)) (T0−1/d).

The resulting expression agrees with a full unitary/symplectic Haar second-moment calculation, but only the explicit monomial-plus-basis procedure is needed. DPS has d=a=c=4, Φ=512, Ψ=192, positive coefficient of T₀ and maximum at T₀=1. The factor becomes `(βΦ+2Ψ)/(a c d(βd+2))`, giving the table. At each exact-linear recursion node, child errors are centered, their Frobenius cross covariances vanish conditional on preceding child history, and the physical undo is unitary. Consequently the one-step factor propagates over all k levels. No tensor-associativity shortcut over quaternions is needed for this *upper*: the bound applies to each actual block child independently.

## The real arithmetic at the leaves

For the complex/quaternion leaf, expand its product into all \(\beta²\) ordered real component products, then assemble the β components with the exact multiplication-table additions and signs. Every component product contributes with sign to exactly one output component. If its scalar round is centered with variance ≤u² times the square of that real product, the total expected squared norm of the leaf error is ≤u²･\(|a|²|b|²=u²|ab|²\) by innovation orthogonality and norm multiplicativity. Thus the same variance parameter applies to the complex/quaternion upper. A real projection can only lower Frobenius norm, and exact multiplication of the embedded real matrices yields the same AB. This construction uses the naive quadratic number of leaf products, not a purported cheapest quaternion multiplier or FP implementation.

`verify_D849_D850_division_algebra_design.py` explicitly enumerates the real, complex and Q8 fourth moments on the Hermitian real test bases (100, 256, and 784 exact equalities) and verifies all rational rates. D846's minimax statements were made over real physical wrappers; here no minimax theorem for all quaternionic schedules or a lower rate for the projected real output is asserted. The scope is a matched exact-linear-model upper tradeoff with explicit cost overhead and a well-defined real multiplication output.
