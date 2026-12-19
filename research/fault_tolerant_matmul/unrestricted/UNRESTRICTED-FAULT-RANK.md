# Unrestricted fault-resilient matrix multiplication

The product list may be redesigned from scratch. No designated base decomposition has to survive. A measurement is a product of an arbitrary left linear form and an arbitrary right linear form. The controller sees the measured product values, with at most f arbitrary replacements, and may choose subsequent forms adaptively. Linear operations and equality are reliable. The proofs use the linear-extension model: the left/right pair tensor is arbitrary. This also applies to a universal block claim using matrix algebras, since A_i=E_0,i+1 and B_j=Σ_i X_ij E_i+1,0 realize A_i B_j=X_ij E_00 for any tensor X. Direct nonlinear feedback from the raw inputs is outside this model.

Let a=mn and b=np for an m×n times n×p product. Over characteristic zero or a sufficiently large field, the exact unrestricted worst-case count for matrix-vector or vector-matrix multiplication is

    a+b+2f−1.

The same count holds for fixed and adaptive protection. Over a finite field F_q with a,b≥2, this fixed optimum is possible **if and only if** q+1≥a+b+2f−1. Every fixed equality design is paired projective univariate evaluation. A more pronounced distinction remains at small fields: over F₂ the length-n dot product needs exactly **2n+1** products adaptively for one fault, but any fixed product list needs **2n+Ω(log n)**. The lower bound is unrestricted, not tied to how the original n monomials were computed.

For a genuine matrix product with both outside dimensions m,p≥2, a fixed list needs at least a+b+2f. An adaptive controller needs at least that many too (as well as any stronger ordinary-rank lower bounds). This last statement is a lower bound, not a sharp formula for arbitrary matrix multiplication.

## 1. Erasure and active-dependence lower bounds

Let L be the linear space of required output functionals on the abstract bilinear input. A fixed list of N measurements corrects f faults exactly when every set left after 2f erasures still spans L. If the surviving measurements do not span L, choose an input tensor invisible on them but with nonzero target output. Split the possibly different measured positions between two corrupted transcripts. Conversely if all such surviving sets span L, any two explanations of the same received tuple have the same output.

Write (P_i=a_i⊗b_i) for the measurement dyads. Their column matrices are A and B. The kernel K consists of coefficient vectors x such that (A,operatorname{diag}(x) B^T=0). Given a target subspace L, call a position active if some representation of some target in L uses it with nonzero coefficient. Including zero as a target is harmless; it includes measurement dependencies among the possible representations. Inactive positions can be discarded. If one erasure can be tolerated, erasing an active position gives another representation of the same target with coefficient zero there. Therefore K has a nonzero coordinate functional at every active position. Over an infinite field, K has a vector nonzero on every active coordinate; for fixed lists over a finite field one may extend scalars first.

After rescaling, (AB^T=0) on the active list. If the left/right supports of L have dimensions a and b, the column ranks of A and B are at least a and b. Orthogonality therefore forces at least a+b active measurements. For the ordinary matrix product these are the full input dimensions by multiplying compatible matrix units. Puncturing k−1 positions first thus gives

    N ≥ a+b+k−1

for any k-erasure-tolerant list with k≥1.

An adaptive controller with worst cost T has another general lower bound. If d_f is the minimum fixed f-erasure detector length, look at its zero path through d_f−1 measurements. Some input tensor with wrong target relative to zero can mimic this initial prefix with f faulty measurements, or else that prefix would already detect f. Continue with honest responses from that input. If T≤d_f+f−1, a zero input could imitate the entire continuation with at most f new errors. This forces T≥d_f+f. In particular T≥a+b+2f−1. No base list is retained in this argument.

## 2. Equality for two erasures forces univariate evaluation

Assume a+b+1 measurements tolerate two erasures. Delete position i. The remaining a+b measurements meet the one-erasure lower bound, so all are active and have a dependency that is nonzero at every surviving index. Thus the original K contains a full-support vector and, for every i, a vector vanishing exactly at i. Work over an infinite extension if necessary. Rescale by the full-support vector to arrange that the all-ones vector belongs to K. The coordinate ratios are now separable, so a generic second vector λ∈K has pairwise different entries. Set (D=operatorname{diag}(lambda)) and (V=operatorname{im} B^T). Then

    V + DV ⊆ ker A,       dim V=b,       dim ker A=b+1.

No coordinate line lies in V because every A column is nonzero. A nonzero D-invariant subspace contains a coordinate line, by the spectral projections of a diagonal matrix with distinct eigenvalues. Thus V cannot contain a nonzero invariant subspace.

Define V_j={v∈V: v,Dv,…,D^jv∈V}. At the first step the dimension falls by at most one. At every later step, D maps V_j into V_{j−1}, so requiring Dv∈V_j again costs at most one. A stalled nonzero step would be invariant. The dimensions are therefore b,b−1,…,1,0. A nonzero seed v in V_{b−1} generates V by its first b powers of D; otherwise its proper Krylov span would be invariant. All coordinates of v are nonzero since the measurement right factors are nonzero. In coordinates, V consists of weighted evaluation vectors of polynomials of degree less than b at the distinct nodes λ_i.

Moreover ker A=V+DV. If (eta_i=prod_{j
e i}(lambda_i-lambda_j)^{-1}), Lagrange interpolation gives Σ η_i λ_i^d=0 through degree N−2. Thus the row space of A is exactly weighted evaluation of all polynomials of degree less than a, with weights η_i/v_i. This proves that the circuit's products are measurements of the product of two full polynomial spaces, after invertible input changes and nonzero measurement scalings. Its total measurement span has dimension a+b−1.

This already rules out equality whenever m,p≥2. Suppose a≤b. The polynomial encodings give an injective map J from the left input space into the right input space: encode A by its degree-<a polynomial and pass that same polynomial through the inverse right encoder. Every measured value, and hence the output, is unchanged on swapping (A,J(X)) with (X,J(A)). But if X is supported in one physical row and A is arbitrary in another row, A J(X)=X J(A) has disjoint row supports, so both sides are zero. Varying the arbitrary row of A forces J(X)=0, impossible for an injection. If b<a, transpose the multiplication. Thus any k≥2 erasure-tolerant formula has N≥a+b+k when m,p≥2, by deleting k−2 positions first.

## 3. Projective equality for all k and the small-field threshold

Now suppose N=a+b+k−1 with k≥2 and a,b≥2. Every puncture down to a+b+1 measurements is a two-erasure equality circuit. The preceding classification shows that the left and right columns of that puncture lie on paired projective univariate evaluations, with matching nodes. It also shows that any a+b−1 of the surviving measurement dyads are independent. In particular the full-list dyad span has dimension a+b−1 and the full kernel has dimension k.

The projective parameterizations glue. For a base puncture and another puncture differing in one slot, their overlap has a+b positions. Choose any a+2 left projective points in that overlap. The two-dimensional kernel of this smaller left coordinate list has projective column ratios equal to the evaluation nodes, up to a common fractional linear transformation. This follows from the same weighted interpolation identity; changing each point's representative only scales its kernel column. Align the two node parameterizations by this transformation. The two induced projective embeddings now agree on a+1 points in general linear position, a projective frame, so the embeddings agree. Thus all left points in the overlap have the same parameter, and the paired right embeddings agree too: any b+1 of these points give a right projective frame. A single-swap puncture for each omitted slot then gives one paired parameterization globally. Any pair of slots appears in some puncture, so distinct nodes never collide.

For a finite base field, normalize three chosen nodes to 0,1,∞. For any fourth node, use a small a+2-point left sublist containing these three and the fourth. This kernel is defined over the base field; its projective ratios are therefore base-field rational, and the same three-point normalization is made over that field. Every globally normalized node lies in its projective line, so N≤q+1. This argument does not assume the initial calculation of the parameterization was over the base field.

For matrix-vector multiplication, encode A as the polynomial with coefficient A_ij at degree ni+j and the vector as the polynomial with coefficient B_j at degree n−1−j. Product degree is at most mn+n−2. The output row i is the coefficient of degree ni+n−1. The transpose case is identical. Evaluate at any N=a+b+k−1 distinct projective points; evaluation at infinity is the leading homogeneous coefficient. A degree-bounded polynomial cannot agree at more than its degree distinct projective points with a different polynomial. This gives correction when k=2f. It also gives an early exit after a+b+f−1 matching evaluations. If that first list agrees with any degree-bounded interpolant, it agrees with the true one, even if some evaluations were corrupted. This proves the claimed exact count and the fixed finite-field threshold. With a one-dimensional input coefficient space, direct coordinate measurement or repetition handles the trivial degenerate cases separately.

For outer-product multiplication (n=1), the corresponding exact large-field count is mp+2f, by encoding at degrees i and mj so every coefficient is one required output. Its lower bound is mp+2f from erasure and output dimension.

## 4. Every minimum one-erasure detector splits into real inner packets

Suppose an ordinary matrix multiplication has a one-erasure detector of length a+b. By the equality case of the orthogonality bound, after one coordinate rescaling ker A=V. The parity space then consists exactly of diagonal multipliers preserving V. This is a unital coordinatewise algebra. Its vectors are precisely the functions constant on each of a partition of the measurement positions: for each pair of distinct classes, a value-separating function yields a linear factor that is one on the first class and zero on the other; multiplying these factors gives the class mask. Coordinate rescaling does not affect the associated partition or invariant masks.

If the field is finite, obtain the initial full-support relation after scalar extension. The coordinate masks preserve both input measurement spaces and have coefficients 0 or 1, so preservation descends. Each block's kernel line is defined by base-field linear equations and is one dimensional over the extension, so its full-support generator also descends. Masks preserve both V and its orthogonal complement.

These masks induce projections P_j on left matrices and Q_j on right matrices. Cross-block multiplication vanishes since no product is supported on different blocks. Equivalently

    (P_j A)B = A(Q_j B).

A matrix supported in one left row is mapped by P_j into that same row, testing against arbitrary B. Similarly Q_j preserves each individual right column. Test a single row against a single column; the row operator for every row and the column operator for every column must be one common inner-index operator E_j. Thus P_j A=A E_j and Q_j B=E_j B. The E_j are mutually orthogonal idempotents summing to the identity. After an inner basis change the detector therefore splits into actual contracted-index packets of widths n_j, with (m+p)n_j measurements per packet and one full-support parity relation in each packet.

## 5. The adaptive boundary at one fault

Suppose a controller claims worst cost a+b+1. The first a+b measurements on its zero path must already detect one fault, or the indistinguishable-prefix argument would require another product. They therefore form the minimum detector just classified.

Consider the last packet to finish on this path. Its sole relation has full support, so until its last measurement every one-fault hypothesis in that packet can mimic the zero path. Set only that last response to a chosen nonzero syndrome. All fault positions in the packet are still plausible, with a known common syndrome scale. At most one query remains. Freeze the rank-one query chosen on this path and restrict its arguments to the packet inputs.

That one query, appended to the packet's fixed detector, would give a fixed one-fault-correcting formula for the packet. For a zero syndrome the detector is already correct. For a nonzero syndrome, shift the noiseless measurement part and rescale to the chosen syndrome: the consistency of the possible error explanations and their distinction by the frozen next query depend only on the linear relations and on the nonzero scale. The frozen query is truthful when the prefix has a nonzero syndrome. Thus the resulting fixed formula protects the packet for every syndrome.

If m,p≥2 this contradicts the preceding unrestricted two-erasure obstruction for that packet. Therefore adaptive one-fault correction needs at least a+b+2. For f≥2 the f-erasure detector lower a+b+f and the indistinguishable-prefix argument give the same asserted a+b+2f lower.

For matrix-vector multiplication and one fault, the adaptive minimum a+b+1 is attained over F_q whenever q≥m+1. Compute the m original products for each inner position, plus their unweighted subset-sum matrix-vector check. A nonzero discrepancy picks one inner position. Only there compute one extra weighted check with m distinct nonzero weights. Comparing it with the original discrepancy scaled by each candidate weight identifies the corrupted main product or the failed first check. The extra check is reliable because the fault has already occurred. The same field threshold is necessary: if the controller attained the minimum, its last packet and its frozen follow-up would be a fixed equality design. A packet of width at least two requires the projective threshold above. A width-one packet has m independent target entries; at total length m+2 its two-dimensional parity space must have distinct projective columns in order that any m surviving rows span those entries. In either case q+1≥m+2.

Hence the adaptive one-fault optimum can hold over a field whose size is independent of the inner length n, while the fixed optimum requires q≥(m+1)n.

## 6. An unbounded fixed-field cost gap, without retained products

Decompose a nonzero rank-one measurement list into components of its column matroid: two positions are in the same component if linked by minimal dependence supports. The dyad spans of distinct components sum directly. Otherwise independent bases within those spans would have a minimal dependence crossing components. Project the target subspace L onto each component and discard components with zero target.

The following elementary rank bound is useful. A connected component whose left and right factor spans have dimensions A and B has dyad span dimension at least A+B−1. To prove it, start with one dyad. Given a proper selected subset, choose a minimal subset J outside it whose dyad span intersects the selected span nontrivially. Such a subset exists by connectivity. Its dyads are independent and their images modulo the selected span have exactly one relation, with all coefficients nonzero. Thus the dyad-span dimension grows by |J|−1. If the left/right factor spans grow by u,v, the nonzero intersecting dyad combination gives a nonzero intersection in the right factor spaces. Applying the quotient by the selected left space to that combination gives a null product of matrices with ranks u and at least v+1. Hence |J|≥u+v+1. The bound follows by induction.

In component j write (alpha_j,eta_j) for the left/right support dimensions of the projected target subspace, (N_j) for its number of measurements, and (s_j=N_j-alpha_j-eta_j). Its parity dimension is at most s_j+1 by the component rank bound. Assume two erasures are tolerated. If two parity columns are proportional, every representation of a target has the same proportionality in those coordinates: choose a representation omitting both positions and subtract. Consequently erasing a representative of one such projective class erases the entire class for representation purposes. After erasing a whole class, the remaining list still tolerates any one additional erasure. By the one-erasure lower bound each class has size at most s_j. Its columns are nonzero by activity, so over F_q

    N_j ≤ s_j (q^(s_j+1)−1)/(q−1).

The sums of the projected target support dimensions cover a+b. If N=a+b+s, then Σ s_j≤s. Summing the class bound gives

    a+b ≤ s q^(s+1)/(q−1) ≤ 2s q^s.

Thus for fixed q, a fixed list requires a+b+Ω(log_q(a+b)) products even for one fault. Puncturing 2f−2 positions adds those products to this lower bound for f faults. In contrast the adaptive construction above attains a+b+1 for any fixed q≥m+1 and arbitrary n in matrix-vector multiplication. For binary dot product the adaptive construction is simply two copies of each product and a third copy at the unique mismatch. This is an unbounded additive gap in the unrestricted model, not just a comparison of ways to protect a retained formula.

The [small binary control](BINARY-DOT.md) proves exact fixed optima for lengths two and three by independent parity-space enumeration. It also gives an Ω(√n) fixed overhead beyond 2n for the subclass whose active measurement list has a zero literal parity sum, using the second moment over its binary parity space. Neither statement assumes a retained formula.

## Replays

    python3 -B unrestricted_online.py
    python3 -B verify_unrestricted.py

The physical replays include projective evaluation at infinity over F₁₁, rational block products, and the exact binary adaptive bound. The structural controls recover the hidden Krylov chains and projective cross-ratios from weighted, basis-changed evaluation matrices, and exhaust all small binary two-term dot-product lists below the six-product fixed optimum. The two-term adaptive optimum is five.
