# F740. Exact generic Koszul ranks for all fully rectangular matrix multiplication tensors

Private proof and prior-art check, no publication. This extends F739's calibrated comparison to every short dimension, rectangle, and large projection size. Given full M=⟨a,b,t⟩, choose the exterior leg containing the a×b variables. Put q=a+b−1. For any exterior projection to d≥q variables, the exact **generic (maximal)** ordinary Koszul rank in degree p is

    t Σ_j binom(d−q,j) min[ b binom(q,p−j), a binom(q,p−j+1) ].       (1)

Here 0≤p<d and out-of-range binomials vanish. This statement concerns the Koszul matrix rank, not the tensor rank. Over a finite named ground field, genericity means over its algebraic closure, and the same expression bounds all specializations even if an open set has no point over the original finite field. All arguments work in every characteristic.

In particular, the best ratio of ordinary exterior matrix rank to its one-term rank, allowing any projection, any exterior degree, and **any axis order**, is exactly

    max[ (a+b−1)t, (b+t−1)a, (a+t−1)b ].                            (2)

The attainment of the basic balanced bound is classical Landsberg–Ottaviani; the ceiling and generic-rank formula are the content here.

## 1. Toeplitz convolution at the balanced quotient

Do the proof for t=1, since the width factors as I_t throughout. The short quotient Q of dimension d gives independent coefficient maps L_i:B*→Q (dim B*=b), i=0,…,a−1. Its Koszul map is

    K_p(b,ω) = Σ_i u_i ⊗ L_i(b)∧ω       : B*⊗Λ^p Q → K^a⊗Λ^(p+1)Q.

Here b in an argument is a vector, not its dimension. At d=q take Q0=polynomials of degree≤q−1, B*=polynomials f of degree≤b−1, L_i(f)=z^i f. Work over an infinite field or the algebraic closure and choose q distinct evaluation nodes x_1,…,x_q. Let ε_j be the evaluation-coordinate basis of Q0. Write an element in the source as tuple (f_S(z)) indexed by p-element subsets S of the evaluation nodes (choose increasing wedge order). For T of size p+1 its Koszul equation is

    Σ_(j∈T) (−1)^pos_T(j) f_(T−j)(x_j) · (1,x_j,…,x_j^(a−1)) = 0.    (3)

If p≤a−1, every such Vandermonde family is independent; every f_S therefore vanishes on all q−p≥b nodes outside S and is identically zero. At p=a−1 the map is square. For p≥a−1 surjectivity also follows by complementary exterior duality and the same injectivity in swapped a,b (transposing the Toeplitz matrix still is Toeplitz). Thus the rank at Q0 is min(b binom(q,p),a binom(q,p+1)).

## 2. At the same quotient, explicitly generate every kernel

It remains to show that for every p≥a the following **universal** family generates the whole kernel at the Toeplitz point:

    f ⊗ L_0(f)∧···∧L_(a−1)(f)∧η,       η∈Λ^(p−a)Q0.        (4)

Every such vector lies in the kernel for arbitrary coefficient maps, since each L_i(f) wedges to zero. Set h=p−a. For each p-subset S, first take the subspace of f_S with f_S(x_j)=0 for all j outside S, all other polynomial slots zero. This whole local subspace is in the span of (4): fix H⊂S of size h, set f(z)=∏_(j∈S^c∪H)(z−x_j), and η=ε_H. Its root set is S^c∪H, of size b−1. The a-fold wedge is supported on exactly S\H, because f is nonzero at exactly those a evaluation nodes and the corresponding Vandermonde is nonzero. Thus the generated vector is supported only at slot S with f_S a nonzero multiple of f. As H varies, the products ∏_(j∈H)(z−x_j) span all polynomials of degree≤h (take the h+1 products omitting one node from an (h+1)-set, the Lagrange basis). Dividing f_S by ∏_(j∉S)(z−x_j) therefore shows that all these local subspaces are generated.

Modulo the local subspaces, coordinates are exactly the values f_S(x_j) for j outside S. They are arbitrary before imposing (3), since q−p≤b−1 and evaluation of polynomials of degree≤b−1 at that many distinct nodes is surjective. Group them by T=S∪{j}. Let Δ_S be the standard ordered Vandermonde determinant on S (Δ_empty=1). Under rescaling the coordinate by f_(T−j)(x_j)/Δ_(T−j), (3) becomes, up to a common nonzero factor,

    Σ_(j∈T) [(1,x_j,…,x_j^(a−1)) / ∏_(l∈T\{j})(x_j−x_l)]
                  · [f_(T−j)(x_j)/Δ_(T−j)] = 0.

Indeed Δ_T/Δ_(T−j) differs from ∏_(l≠j)(x_j−x_l) by the sign (−1)^(|T|−1−pos_T(j)). The kernel criterion is exactly that the rescaled values are evaluations of a single polynomial γ_T of degree≤h. Such evaluations satisfy the displayed equation because the sum of Lagrange leading coefficients is zero for a polynomial of degree ≤a−1+h = |T|−2. They fill the kernel because the weighted Vandermonde rank is a and the kernel dimension is |T|−a=h+1.

Now fix T and H⊂T, |H|=h. In (4) take f(z)=∏_(j∉T)(z−x_j), and η=ε_H. This polynomial has degree q−(p+1)=b−2−h, is zero outside T and nonzero inside it. All nonzero slots S have S⊂T, so the only grouped coordinates where the result can be nonzero are in the single block T (other j outside S have f(x_j)=0). For j∈H its T-coordinate is zero because T−j omits η's fixed factor; for j∈T\H it is nonzero because both its f value and the a-fold Vandermonde coefficient are nonzero. Its polynomial γ_T is therefore a nonzero multiple of ∏_(j∈H)(z−x_j). Again varying H gives every degree≤h polynomial. Hence (4) spans the grouped quotient kernel as well as the local subspaces, so it generates the whole kernel. If p=q there are no grouped blocks and only the local case is necessary.

## 3. Padded Toeplitz attains maximal rank on all larger projections

For d≥q write Q=Q0⊕Q1 with dim Q1=d−q and specialize all coefficient maps to the above maps inside Q0. The exterior map is a direct sum over Λ^j Q1, with each copy the map at Q0 in degree p−j. At this specialization its entire kernel is in the span of the **same universal family** (4), now with η∈Λ^(p−a)Q. This follows by wedging each generator from §2 with the Q1 exterior factor; the Q0 blocks in degrees <a have zero kernel (the square degree a−1 is invertible). Out-of-range grades in the block cause a zero domain or a top exterior degree already covered.

This provides a certified upper on generic rank: the span in (4) is itself the image of a polynomial matrix in the L_i (or choose finitely many constant f,η giving a basis at specialization); hence its rank at generic L_i is at least the rank it showed on the padded Toeplitz point. Since the generators are *always* in the kernel, generic kernel dimension is at least the padded Toeplitz kernel dimension. Conversely the generic rank of K_p is at least the rank of the padded point by minors, so equality follows. This proves (1); the distinction between specializing the kernel-generator matrix and specializing the flattening rank is essential.

For d<q, dimension alone bounds the ratio by (a+b)d/(d+1)≤q. For d≥q, divide the formula by binom(d−1,p) and use Vandermonde's binomial identity: the ratios are a weighted average over j of the Q0 ratios at p−j, each at most q by the same dimension argument. If a grade has zero denominator it also has zero corresponding rank and contributes no weight. The balanced Q0 degree a−1 attains q: the projected map is square invertible, b binom(q,a−1)/binom(q−1,a−1)=q. Tensoring by t proves the stated cap for this axis; permuting axes proves (2). Restricting paired legs or further projecting the exterior leg cannot improve the maximum just established.

## 4. Prior-art status and falsification checks

- The balanced attainment and binary-form convolution are known: Landsberg–Ottaviani (arXiv:1112.6007 and associated book Theorem 2.5.8.1), Landsberg–Michałek (arXiv:1608.07486). Landsberg's *Geometry and Complexity Theory* §5.2.10 explicitly computes some kernels in the unprojected case via Schur modules and supplies their general inclusions. The present general kernel-generation step and maximal ranks over **arbitrary larger projections** were not found in that source. This note does not claim novelty for a matching isolated unprojected rank or absence of known representation-theoretic equivalents.
- As a strong falsification check, (1) at a=b=t=6, d=36, p=17 gives exact ratio 51300/899 (rounds to 58), exactly matching the known book exercise for the unprojected calculation. At k=3 and d=9,p=4 it gives single-width matrix rank 306, matching §5.2.10. F738 sampled overprojected generic maps in other sizes and matches the predicted maxima, with some finite-field specializations lower as expected.
- F739's small-case one-leg substitution comparisons are separately justified; (2) alone makes no barrier claim about substitution, arbitrary simultaneous Koszul maps, Kronecker exterior methods, or fully general linear matrix flattenings. As a numerical lower on square multiplication, the standard q t is not new; the theorem identifies exactly what one ordinary Koszul matrix can ever certify.
