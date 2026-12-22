# D694. Literal diagonal stability with an arbitrary number of surplus terms

Private independent weaker extension of C889's one-extra-term lemma; superseded by the sharp b−2s proof in C890, audited in D696. The explicit one-slack bound b−2 remains stronger at s=1. The purpose here is a uniform drift bound depending on slack, independent of the number of externally pinned products. No new undecidability claim for elementary two-product-only paths is inferred.

**Lemma.** Let K be an infinite field, and let S∈A0⊗B0⊗C0 have rank r. Suppose the b vectors a_i, b_i, c_i form bases of complementary spaces A1,B1,C1, respectively. If

    T = S + sum_{i=1}^b a_i⊗b_i⊗c_i

is written as N=r+b+s nonzero rank-one terms, at least b−10s of the displayed b diagonal terms occur **literally as rank-one tensors** somewhere in the list. For K of size q, the same proof gives b−(8+2/(1−1/q))s, in particular b−12s. As usual the bound is vacuous if it is negative. Extra ambient directions in each factor space can be absorbed as part of A0/B0/C0; the lemma does not require the terms of a nonminimum list to stay in the actual marginal spans of T.

### 1. Quotient controls and the invertible diagonal rows

Select b displayed terms whose A1 factors are independent; call them E_j. The A1 projection of T has A-marginal A1, so such a choice exists in any decomposition. Let R be the other r+s terms. Quotient A by the full A factors of E_j, identifying the quotient with A0. Project B onto B0. The transformed sum is S, with C still full. The span of the r+s projected AB dyads has dimension at least r: if one expresses every dyad in a basis of a smaller span chosen from those rank-one dyads, then absorbing coefficients into C and projecting to C0 gives a formula shorter than r. Thus its relation space has dimension at most s. Every exterior C1 coordinate functional on the R terms gives a coefficient relation in this same relation space. Equivalently the matrix of exterior C columns of R has rank at most s. Denote its span by V⊂C1. Interchanging B and C in this quotient argument gives a span U⊂B1 of dimension at most s for the exterior B factors of R. No inference about the other full components of R is made.

Use the A1 linear functional lambda_j selecting the A1 projection of E_j and kill A0. Since the projections are a basis, lambda_j applied to the A–exterior tensor yields a B1×C1 diagonal matrix D_j whose coefficient row d_j has entries lambda_j(a_i). All such b rows form an invertible b×b matrix. If e_j,f_j are the exterior B and C parts of the chosen term E_j, one has

    D_j = e_j⊗f_j + Q_j,  with Q_j ∈ U⊗V.

Project B onto B1/U. The projected D_j has matrix rank at most one, so all quotient images of B-axis vectors indexed by the support of d_j span a space of dimension at most one. Projecting C separately gives the same assertion about V. The first projection does not quotient the opposite leg, so the support is **still the actual support of d_j**, with no possible cancellation among its opposite basis columns.

### 2. Which diagonal supports can obstruct literal reading?

In B1/U mark an index if its coordinate ray projects to zero, or if its nonzero image is proportional to that of a different axis. At most 2 dim U indices are marked. Indeed the zero axes contribute independent unit vectors in U; each disjoint projective class of size t>=2 contributes a (t−1)-dimensional relation space supported on that class, and t<=2(t−1). Count independent spaces on disjoint supports. Similarly mark at most 2 dim V indices in C1/V. Write B for their union, b0=|B|<=2(dim U+dim V). 

For any good (unmarked) index l, a row d_j seeing l has all its other support indices in U on the B side and in V on the C side, since the nonzero image of l is the only one in its projective class and every image in this row must lie on its line. Such a row sees no other good index. Every good l is seen in at least one row (invertibility); at most b0 good indices are seen twice or more, because there are only b rows and at least b−b0 distinct good indices sharing them.

For a good l that is seen once, in row j, the *full* factors of E_j in B,C are scalar multiples of the literal outer b_l,c_l. To show C, take a B1 functional annihilating U and nonzero on b_l, extend it by zero on B0, and contract the full tensor with lambda_j and this functional. It annihilates all terms of R and all other selected E terms. On the diagonal source it gives a nonzero scalar times c_l because every other support index of d_j was in U. The same argument with C1/V gives the full B factor. Neither argument uses confinement of any original displayed term.

### 3. Reading the full A factor despite hidden off-support corrections

Consider the map from the b-dimensional coordinate diagonal space to (B1/U)⊗(C1/V). Let K0 be its kernel, and let Z0 be the union of supports of its coefficient vectors. Every such diagonal matrix lies in U⊗C1+B1⊗V, hence has rank at most dim U+dim V. As a diagonal matrix its rank is exactly the Hamming weight of the coefficient vector. Thus |Z0|<=dim U+dim V over an infinite field, by choosing one vector of K0 simultaneously avoiding the finitely many nontrivial coordinate-zero hyperplanes. If K is finite, a uniform vector in K0 has nonzero coefficient at each active coordinate with probability 1−1/q, giving |Z0|<=(dim U+dim V)/(1−1/q). This bound does not count labels twice if several independent kernel vectors occur.

For l outside Z0 the coordinate coefficient of l factors through the quotient diagonal map. In particular there is a dual functional Lambda_l on the quotient pair space with value 1 on the projected literal b_l⊗c_l and zero on all other projected displayed diagonal pairs. Projecting both legs kills R (its B factor projects to zero already), and maps the E_j pair dyad to the projected D_j because Q_j dies. Thus applying Lambda_l to T yields full A vector a_l, while applying it to the displayed list gives a linear combination of full A factors of E_j with coefficients d_j(l). If l is also good and seen once this uses the one E_j from §2. Its full B/C product is a scalar times the literal pair. On the projected pair that scalar equals d_j(l) by Lambda_l. Therefore the entire rank-one product E_j equals a_l⊗b_l⊗c_l, not merely a ray or a projected equality.

The number of excluded labels is at most b0 bad + b0 multi-seen good + |Z0|, giving ≤(4+1/(1−1/q))(dim U+dim V) with the infinite-field factor 1, hence the stated 10s/12s.

## Path consequence and scope

With fixed rational rank defect at most s, prepare external atoms (k+10s)-wise independent modulo the core in Q instead of (k+2)-wise as in C889. Along any same-count k-packet path the collection of untracked original indices and touched tracked ones fits that bound; restoring the literal terms given here keeps at most 10s original exterior terms untracked at each stage. A final total shortening by **s or more** forces a rational-minimum or too-short collected decomposition, so the exact C881 literal splitting may be used at that endpoint. This does **not** make a single one-product shortening decisive when the original slack exceeds one, nor claim a universal tight constant for slack. At s=1 use the more precise C889 b−2 lemma. 

The argument uses only rank and quotient linear algebra, not an unrestricted direct-sum additivity theorem, any computational black box, or an approximation. C889 §1 is the one-slack starting point. No publication.
