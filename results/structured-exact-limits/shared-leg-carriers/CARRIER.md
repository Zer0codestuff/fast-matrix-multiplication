# The exact many-sector copy bound and its equality cases

We consider ordinary split bilinear matrix-product wrappers with one common first leg. The source copy has independent right/output sectors, and every target sector asks for its own first bank and a dot factor of width n. Arbitrary two-sided maps are allowed within a sector. The lower bounds also hold for cross-sector maps that must work with the same coefficients for every choice of source blocks, by specializing to one nonzero scalar block. The specialization isolates the scalar slice identity below when the wrapper maps are coefficient-uniform. These are copy bounds for that model, not scalar rank lower bounds for one ordinary square product.

Write q=2^(M−1) for the number of subsets containing a specified index of M. For every field and all M,n≥1,

    L ≥ ceil((2−1/q)n).

If n=cq, equality is possible over every ring with a unit. Over a field, after dropping zero slots and up to individual nonzero scaling and permutation, **every** optimal first dictionary is the union of c copies of the Boolean subset construction, each with its own nonzero vector of coordinate weights. Gates need not have disjoint support in the hypothesis.

For M≥2, write n=cq+t with 0≤t<q. Over F2 and over Z the rounded lower bound is attained **if and only if t belongs to {0,q−2,q−1}**. The upper maps for these residues use only 0,1,−1 and work over all associative unital rings. The result gives a complete tightness criterion, not the native optimum when the lower is strict.

Over every field of characteristic different from two, equality in the rounded lower bound also holds when t=q/2, using c ordinary Boolean dictionaries and one signed half dictionary. When M≥4 this residue is absent from the native list. The first example is width 4, four sectors, eight copies over Q versus nine over Z or F2. The family has unbounded width and arbitrarily many sectors.

## 1. Rank puncturing, without assuming disjoint recoveries

For each sector g its scalar slice identity is

    Σ_i ell_i(x) T_(g,i) = x_g I_n,       rank(T_(g,i)) ≤ 1.

Fix h and x=e_h. Let s be the size of the support of the live first forms, so s≥n. For any g≠h, the sum of those same s terms at x=e_h is zero. Factor the terms as columns times rows, with an invertible s×s diagonal in the middle because the first coefficients are nonzero. If the two factor span ranks are u,v, Sylvester gives u+v≤s. Project away the smaller span in that sector, on its own side, and use any section on the other side. This sends every one of the s terms to zero and preserves a dot width at least max(0,n−floor(s/2)) in every remaining sector. Now set x_h=0 and drop the s slots. All inductions may use the same common surviving first list; only the sector-specific other maps change.

Put beta_M=2−2^(1−M). The one-sector lower is L≥n. By induction L≥s+beta_(M−1)(n−s/2); the inequality still holds if the last parenthesis is negative, simply from L≥s. The slope in s is 1−beta_(M−1)/2>0. Its minimum over s≥n occurs at n and gives beta_M n. Rounding gives the claimed integer lower. The same proof yields the real-valued heterogeneous lower Σ_(j=1)^M 2^(1−j)n_j for decreasing widths n_j: induct with the clipped widths max(0,n_j−s/2), which stay decreasing. The largest width goes first. This need not be the best heterogeneous lower.

## 2. Equality forces a weighted subset dictionary

Suppose L=beta_M n exactly. Every choice h in §1 must have s=n; the surviving dictionary on x_h=0 also attains its real bound at width n/2. Keep the actual first forms after projection; even a redundancy in the nonzero slots would be excess. Induct. For every subset J of deleted coordinates not containing h, exactly n/2^|J| of the original forms vanish on all coordinates in J and are nonzero at h. Taking J=[M]−{h} shows c=n/2^(M−1) is an integer. Inclusion-exclusion shows that every nonempty support S occurs exactly c times. For example, choose h∈S, first insist on zeros on its complement, then exclude zeros on S−{h}; the count is (n/2^(M−|S|))(1−1/2)^(|S|−1)=c. No zero first form can appear.

Fix a sector h. Its n active terms at e_h must be two bases, since together they sum to the identity. Normalize them to the diagonal basis of the target matrix space. On x_h=0, their c pure h forms disappear. The other n−c diagonal positions give a generically invertible (n−c)×(n−c) pencil. The inactive group has exactly n−c slots and must cancel that pencil. Compress to those diagonal positions, then use a generic nuisance point in an infinite extension if needed. The inactive group is again a pair of bases. Its determinant is a nonzero constant times the product of its n−c first forms. The diagonal side has determinant the product of the n−c restrictions of the active mixed forms. Unique factorization therefore matches the two projective multisets, with multiplicity. Normalizing a form by a nonzero coordinate descends this matching of rays to the native field.

For a nonempty support S with h∈S and |S|≥2, the multiset of forms supported exactly on S projects onto the multiset supported exactly on S−{h}. Iterated restriction of the c full-support forms recovers all supports. This proves necessity, including multiplicities. For sufficiency, for each full-support vector a use one slot with first form Σ_(j∈S) a_j x_j for each nonempty S. In sector h use its literal singleton and the differences between S∪{h} and S when h∉S and S≠∅. These give q disjoint copies of a_h x_h, so scale by its reciprocal. The special choice a=(1,…,1) works over all associative unital rings. The check is coefficientwise in the ordered bilinear identity.

For the half dictionary, use all q forms x_1+Σ_(j>1) s_j x_j with independent signs. In h>1 flip sign j=h, and divide the signed difference by 2. In h=1 flip all the signs and divide the sum by 2. Each sector has q/2 channels. Combine with c full dictionaries to get L=(2c+1)q−c and n=(c+1/2)q, which is the ceiling of the general lower.

## 3. The binary carrier at the rounded bound is forced

Write n=cq+t, 0≤t<q. Suppose the exact binary budget were L=c(2q−1)+2t. The first map has no zero slot because deleting one would contradict §1. View each slot as a nonzero linear functional a on F2^M, and let m(a) be its multiplicity. For x≠0 the word has weight w(x)≥n since some target slice has rank n there. Each column is live on q words, so the nonnegative weight excess e(x)=w(x)−n sums to

    Σ_(x≠0) e(x) = qL−(2q−1)n = t.

Binary character orthogonality at each nonzero a gives

    m(a)= n/q − q^(−1) Σ_(x≠0) e(x) (−1)^(a(x))
        = c + (2/q) Σ_(x:a(x)=1) e(x).

Since t<q, m(a) is either c or c+1, and the weighted cut sum is either 0 or q/2. If t=0 we already have the full subset case. Otherwise let W be the span of the excess support, of dimension d≥1. For a|W≠0 the cut meets some positive-excess vector, so its sum is q/2. The restricted Fourier transform of e on W is t on the trivial character and t−q on every other character. Inversion with e(0)=0 gives

    t=q−q/2^d,       e(x)=q/2^d for all x∈W−{0}.

As t is integral, d≤M−1 and W is proper. The dictionary consists of c copies of every nonzero form plus one extra for a|W≠0. This forces the dictionary whenever the rounded bound holds, though having that dictionary does not by itself guarantee enough matrix channels.

## 4. A one-excess diagonal compression has linear mismatch

Let two lists of nonzero linear forms give diagonal pencils D(z) and A(z) of sizes R+1 and R over any infinite field, and suppose constant maps satisfy P D(z) Q=A(z). Choose a common nonzero reference for all forms and normalize each diagonal by its reference value. Absorb the fixed diagonal factors into Q or P so that P Q=I_R, without changing projective rays. In the coordinates im(Q) ⊕ ker(P), the normalized D(z) has blocks

    D(z) = [ A(z)  u(z) ]
           [ v(z)  w(z) ].

The D(z) commute, and A(z) commute. Thus u(a)v(b)=u(b)v(a). If one cross map vanishes identically, the block triangular determinant implies the target list is a submultiset of the source list; there is just one unmatched source ray. Otherwise choose a where both cross maps are nonzero. The rank-one identity then forces u(b)=alpha(b) u(a), v(b)=alpha(b) v(a) for the same linear alpha. For b∈ker alpha, commutation with D(a) gives A(b)u(a)=w(b)u(a) and v(a)A(b)=w(b)v(a).

Consequently every target coordinate whose normalized weight does not restrict to w on ker alpha is an invariant coordinate for the entire D family and has exactly its same full weight there. Remove those common weights. The remaining matrix is scalar w(b) on ker alpha, so all of its source weights and all remaining target weights restrict there to w. They belong to one affine line in the space of normalized weights, hence one projective line before normalization. The argument works after scalar extension for a finite base field. It concerns a fixed diagonal pencil compression, not arbitrary diagonal tensor equivalence.

## 5. The remaining binary residues

Select h with x_h|W≠0. Choose x∉W with x_h(x)=1: if a vector outside W has x_h=0, add a vector in W with x_h=1. Exactly n slots are active at x. In sector h normalize those active factors to the diagonal basis, as in §2. There are c+1 pure h positions. On x_h=0 the active mixed side is diagonal of size R=n−c−1, while the inactive list has L−n=R+1 slots. Thus its compressed pencil would satisfy §4.

Each nonzero nuisance form b on x_h=0 has exactly two possible full lifts over F2. Write a for its inactive lift a(x)=0; the active one is a+x_h. The inactive multiplicity exceeds the active one by 1 precisely when a|W=x_h|W. In the space of forms a with a(x)=0, restriction to W is onto because x∉W. The condition cuts out an affine fibre of dimension M−1−d, not containing zero. Its linear span has dimension M−d. Restriction to x_h=0 is an isomorphism on this space of inactive forms, so the extra source rays have that same span, including after scalar extension. If d≤M−3 this contradicts the projective line condition in §4. Hence only t=0, q−2, q−1 are possible. Reduction modulo 2 gives the same necessity over Z.

Here are integral maps for the final two residues. It is enough to take c=0, then add c independent full Boolean dictionaries.

- At width q−1 remove any one full subset slot and discard the one channel that used it in each sector. This gives q−1 channels and 2q−2 slots.
- At width q−2 take a partition [M]=A⊔B with both parts nonempty. Use unweighted subset forms ell_S=Σ_(j∈S) x_j and remove ell_A, ell_B, ell_(A∪B). Consider h∈A (the other case exchanges the two parts). If A={h}, the deleted slots remove exactly the pure channel and the channel joining the B slot to its h extension. Otherwise the three missing slots destroy three old channels. Their three unmatched partners can be recombined into the one channel

      ell_(B∪{h}) − ell_((A−{h})∪B) + ell_(A−{h}) = x_h.

  This uses only positions from those three destroyed channels. Thus exactly two old channels are lost, while the budget drops by three to 2q−4.

These constructions do not divide in the target ring. At width q/2 and M≥4 the dyadic dictionary of §2 works but the residue is not in this native list. For M=1 the single target width n costs n copies.

Earlier signed-half constructions concern a chosen pure-free dictionary. They do not give an obstruction for an arbitrary binary carrier with both pure and mixed forms. [Griesmer's bound](https://doi.org/10.1147/rd.45.0532) already gives the same real lower in the binary divisible family; it supplies neither the all-field lower nor this forced diagonal-pencil obstruction above it. The signed subset constructions are not claimed as new codes. Background results on [two-query linear dictionaries](https://doi.org/10.1137/05063605X) and [shared-leg polynomial separation](https://arxiv.org/abs/2610.18914) have different hypotheses. No cryptographic interpretation or claim is needed.

## Replay

Run `set -o pipefail; shasum -c SHA256SUMS && python3 -B verify_carrier.py | cmp - carrier-replay.json`. The standalone replay expands the exact ordered carrier constructions, including the three-deletion repair over several small fields and Q, verifies the saturated support and restriction count for independently weighted dictionaries, verifies the forced binary word spectrum and projective obstruction for selected instances, and checks a nontrivial one-excess diagonal compression over Q with unmatched rays on an actual line.
