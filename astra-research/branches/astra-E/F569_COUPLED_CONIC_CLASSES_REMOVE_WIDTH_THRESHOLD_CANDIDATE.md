# Coupled conic classes force positive-dimensional generic kernel without a width threshold

Private candidate optional terminal refinement of F565/F568. It uses the actual independent missing classes from the physical diagonal identity rather than only the number of conic points. Pending review. Together with F568's rational scalar/growth/Cartan and square fixes, it would remove the last minimum-width constraint: exact rational candidate R_Q⟨n,2,m⟩≥(n+2)m+n−1 for all integers n≥7 and m≥n. F566 is the independent n6 half-line; neither proof under review is replaced until audits. No border rank, upper, other-fields or priority assertion.

## Coupled rank-one bound

Let A,B be vector spaces of dimensions n,m with m≥n≥4. Suppose a linear subspace V⊂A⊗B has dimension m+n and comes from the constant physical crossed rowspace in F441. Let x∈A* be a general left contraction; its kernel C within V has vector dimension n by strong normalization. Suppose the projected exact diagonal identity yields N=(n−1)m−n slots whose missing classes are independent modulo V, each furnishing the corresponding rank-one conic in V. This is just the old F441 choice, and we retain its specific independent missing class for each conic.

For slot i use independent left vectors u_i,v_i and right rows x_i,y_i. Constancy gives

    u_i⊗y_i, v_i⊗x_i, v_i⊗y_i−u_i⊗x_i ∈ V;
    c_i=[u_i⊗x_i]=[v_i⊗y_i] ∈ (A⊗B)/V.

The c_i are the N independent missing classes. A general left cut meets each conic in a point with left direction a_i=u_i+t_i v_i, finite t_i after avoiding a finite list of hyperplanes; its right direction is b_i=y_i−t_i x_i. These points are distinct by the F441 argument: two distinct conics meet only finitely and their left hyperplanes can be avoided. The crucial coupling is the exact identity

    c_i=[a_i⊗x_i],

because v_i⊗x_i already lies in V. Thus every missing quotient class can be represented with the very same left factor as its rank-one cut point (but a different right factor).

Assume the rank-one locus in P(C) is finite. Partition the chosen point vectors a_i⊗b_i into their matroid connected components. For component j let r_j be the vector rank of its pure points, and a_j,b_j the dimensions of their respective left and right factor spans. Then Σr_j≤n because the component spans form a direct sum inside C. Within that component the missing class representatives reside in its full left factor span tensored with B, and its own r_j-dimensional pure span is already in V. Therefore it contributes at most m a_j−r_j independent missing classes to the quotient. Sum over components to obtain

    N≤ m Σa_j − Σr_j.

For a singleton, a_j=r_j=1. Every nontrivial connected component has more points than its rank. Neither side span can have dimension1 (two points would share a factor, giving a whole rank-one line) or dimension2: in that case, regarding its pure lines as kernels of a pencil with r_j inputs, finite intersection implies each nonempty kernel has dimension1 and there is a nonzero homogeneous maximal minor of degree r_j (otherwise infinitely many parameter values give lines). Hence at most r_j distinct points would be possible. It follows b_j≥3 for every nontrivial component. Now Lovitz–Petrov Theorem 6 gives a_j+b_j≤r_j+1 on each connected component, so a_j≤r_j−2 there. There is at least one nontrivial component since N>n on the stated m,n range. Consequently

    Σa_j≤n−2,  Σr_j≥1,  so N≤m(n−2)−1.

But N=(n−1)m−n≥m(n−2), since m≥n. Contradiction. Thus the generic rank-one intersection in P(C) has positive dimension for **all** m≥n in this argument. This is not a bound for arbitrary unrelated conic points; the identity c_i=[a_i⊗x_i] is indispensable.

## Terminal use and scope

When the H26-style determinant comparison forces left rank-two output span to be precisely N, the same old F441 argument makes the physical cross rowspace constant. The calculation above forces a positive-dimensional generic rank-one locus in its left kernel, hence a total jumping locus of dimension≥2 (finitely many fixed left-ray curves are avoided; nonconstant projected curves meet generic left hyperplanes in finite sets). Arrondo Theorems 2.8/3.7 then exclude the resulting rank-one locus for (s,base,t)=(n,m−1,m+n): its maximum allowed dimension is two, and no equality examples have these parameters. This replaces any 2^(n−1) or central-binomial cut-off. The physical and crossed n≥7 parts remain exactly those explicitly checked in F565/F568, including the small n/m adjustments; this note adds no assumption to their kernels.

Primary references: [Lovitz–Petrov, Theorem 6](https://arxiv.org/abs/2103.15633), and [Arrondo, Theorems 2.8/3.7](https://arxiv.org/abs/0807.1645). The general theorem is still a private candidate until those preceding deltas are independently reviewed. There is no claim below n6, or for m<n except the ordinary cyclic/transpose equivalence of the physical matrix multiplication tensor.
