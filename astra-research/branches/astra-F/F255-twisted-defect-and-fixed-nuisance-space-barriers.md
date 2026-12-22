# F255 — A summed-defect identity and an exact nuisance-space barrier for repeated F8 probes

Two scoped results for the probes of F247/F250. Neither closes five-lane rank 29, and neither is a full MM rank statement.

## 1. Binary summed defects force twisted-bank rank losses below twice the flattening rank

Let E=F_(2^d), d≥2, Q=2^d, N=dm, and write an arbitrary binary probe decomposition in trace-grouped form (M_u=L D(u)R), where (D(u)_{jj}=\operatorname{Tr}(a_j u)). For each nonzero u, extend F247's active defect projector (I-P_u) by zeros on inactive positions, obtaining (Delta_u) on the whole r-slot space. Let (mu_a=a^{Q/2}) (the field square root). Define twisted column banks by (L^#_a=M_{mu_a} L_a), and twisted row banks by (R^#_a=R_a M_{mu_a}), all over F2.

**Exact identity**
    (sum_{u\ne0}Delta_u = R^# L^#.)

To see this, the diagonal selectors sum to zero (each label is active on Q/2, even). The (a,b) block of the remaining sum is (R_a M_{	heta(a,b)} L_b), where
    (	heta(a,b)=\sum_{u\ne0} u^{-1}\operatorname{Tr}(au)\operatorname{Tr}(bu)=a^{Q/2}b^{Q/2}).
Expand the traces into Frobenius powers. The exponents of u are (2^i+2^j-1), between 1 and Q−1. Summing over the multiplicative group kills every exponent except Q−1, achieved only at i=j=d−1, and that sum is 1 in F2. This proves the identity without any assumption of symmetry, group ranks, or minimality of the tape.

Put (delta_L=N-\operatorname{rank}L^#), (delta_R=N-\operatorname{rank}R^#). Rank subadditivity and Sylvester applied to the identity give
    ((Q/2)r-(Q-1)N ≥ N-delta_L-delta_R),
so a rank below 2N requires (delta_L+delta_R≥(Q/2)(2N-r)). In particular five F8 lanes at rank 29 need total twisted deficiency ≥4. This is a necessary condition, not an all-m lower bound of 2N.

In fact (L^# R=0) and (L R^#=0). To check, extend scalars to E and split the repeated multiplication representation into d blocks indexed by k, with eigenvalue (u^{2^k}). Let (D_j) denote the diagonal powers (a^{2^j}). Comparing coefficients of the independent Frobenius functions on E gives (L D_j R=Pi_j), the projector onto block j. In block k, twisting L or R inserts (D_{k-1}) (index cyclic modulo d), and the corresponding row or column block of (Pi_{k-1}) is zero. This also shows that individual full twisted rank would already force r≥2N. No inference from mere vanishing of one block after irreducible scalar extension is used.

## 2. Restricting to the standard lane nuisance space cannot save a product

For d=3 in the same split coordinates, a right coefficient vector (y↦\operatorname{Tr}(sum_j b_j y_j)) has b_j, b_j², b_j⁴ in the three input blocks on lane j. For a common decoder a, a right row's **nuisance signature** means the six off-diagonal entries (a^{2^i}b_j^{2^k}) indexed by i≠k, concatenated over j. They are exactly the undesired entries of the decoder-right Kronecker map in split coordinates. Define the standard six-product lane tape from F247, whose (a,b) pairs in bit labels are
    ((7,1),(5,4),(1,2),(2,5),(4,3),(3,6)).
Let K0 be the E-span of their nuisance signatures for one lane. The elementary finite test in `f255-replay/check_f255.py` proves that for each a the possible b with nuisance signature in K0 are precisely zero or the **one** listed b, with only zero at a=6. This is a complete 7×8 finite check by rank over E, not an observed regularity.

For m lanes let K be the direct sum of their anchored standard nuisance spaces. Suppose every right row of any new tape has nuisance signature in K. The finite one-lane condition forces each right linear form for decoder a to lie in the binary span of the old standard per-lane forms for that same decoder. Therefore its whole decoder-right vector is in the span of the old 6m decoder-right vectors, preserving the decoder grouping. The old vectors are independent: for a single lane a dependence would compress its verified six-term tape to at most five, violating F247; across lanes the right factor supports are disjoint. They consequently force **unique** left coefficient columns for the original target when expanded in the old decoder-right complete list. In each group the forced left columns from different lanes are independent (one nonzero coordinate form in each lane). Thus every new tape needs at least the old number of terms in each decoder group, and total ≥6m.

In particular puncturing or changing one standard 30-row five-lane right bank only inside its anchored nuisance **span**, even into a hyperplane of that span, cannot find 29. This statement does not constrain a witness whose nuisance space rotates. Independent changes by multiplication/Frobenius on the scalar lane rescale/permutate the finite checks in the obvious way if the anchor coordinates are transformed with them; the proof above uses the specified standard bank, not an assertion about all six-term scalar algorithms. Nothing published.
