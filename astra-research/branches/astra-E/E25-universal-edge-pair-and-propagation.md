# E25: universal edge-pair tensor, restricted compression barrier, and E20 propagation

## Universal 13-variable edge pair

In the final E20 scheme, the two ordered ordinary edges (i,j) and (j,i) carry 24 products. These 24 products are the linear image in all three modes of a fixed cyclic tensor over Q in 13 variables. Write seven base variables u,v,s,p,U,V,P; six special variables w,W,q,Q,t,n. Set
    D=u+v-U-V, S=s-D, K=p+u+v, L=P+U+V, T=n+D, N=t+D.
Then use all three cyclic placements of each of the eight triples
    (u,v,w), (-u,s,t), (p,q,K), (-p,n,s),
    (U,V,W), (-U,S,T), (P,Q,L), (-P,N,S).
See edge_pair_abstract.py. For d27 each mode equals its exact row space after the four unique special contributions are scaled by the supplied primitive term weights. The exact universal factor maps follow from edge_pair_symbolic_universal.py: 2,618, 3,410 and 2,475 Q(m) zero checks for the 11 relations in each factor's 24 columns, with m=d-6; all realizable equality classes at m>=2 are obtained by specialization. Thus any one-product unrestricted improvement of this 13-dimensional tensor would remove C(m,2) terms in E20 for all integer d>=8, without overlapping any disjoint edge packet.

A rank-23 decomposition is not obtained. Exact ordinary collision flips (including a depth-eight beam representing >142,000 states), numeric reconditioned CP and constrained cyclic fits do not certify a candidate. The initially small unweighted ALS residual was a scaling artefact and not an exact result. Unrestricted rank is provably at least 20: substitute the six special slices in one mode, which can only affect the D×D slice corners. The block triangular p=1 Koszul matrix after a 3-dimensional projection has two forced diagonal blocks of rank 14 each, and a rank-one term contributes at most 2: this gives fourteen residual products and total 6+14=20 (a 6-dimensional p=2 projection independently gives 132/10, rounded up). See abstract-edge-pair-robust-koszul.json.

The grade-one W×D×D block has exact rank 8, not 7. The four single-special slices are rank one, with independent W labels. Remove them by substitution; every change to the remaining two slices is in the span of the four removed matrices. Project away those four by the row/column selectors (1,1,0,0) in edge_pair_graded_substitution.py. A surviving matrix pencil member (coefficient t=n) has exact rank four. Thus any algorithm whose rank-one factors are each homogeneous in D versus W must have at least eight terms in each of the three grade-one sectors, so at least 24 in total even without requiring cyclic invariance. A 23-product exact algorithm must mix grades in at least one summand. This constraint does not rule out ungraded rank 23.

## Finite closure propagation in strict dated Q/Z source universe

The prior includes the user's pre-existing bounds, and the earlier Astra E12–E16 plus C17 symbolic families. Here E20 is the only additional source. The operations are symmetrization, crop, axis block split, and Kronecker product, with padded leaves allowed. Results:
- Cap 64, 45,760 formats, 24 improved (12 original E20 sizes and 12 new sizes via split). Example 49×53×63 rank 73,354, prior 73,398. 
- Cap 96, 152,096 formats, 87 improved (13 original and 74 split). Example 51×55×74 rank 91,198, prior 91,244.
- Cap 128, 357,760 formats, 148 improved (13 original and 135 split). Example 57×58×111 rank 149,325, prior 149,373. No improvement found by propagating E20 through a Kronecker product in those caps.
- No change in the best scoped cyclic tensor-power exponent of these exact finite schemes. The prior 32×32×32/14,180 seed still determines it, about 2.758314. This is not a claim about the global matrix-multiplication exponent.
- Direct new large point 61×65×66 = 107,690 products, compared with 107,874 strictly external, 107,846 including the user's prior, and 107,746 including earlier Astra E. The native concrete file passed all 68,481,656,100 Brent equations and three noncommutative block trials with zero violations; the uncompressed SHA-256 is c6bc459087543ab873b0f70b926c3eee6d7110004ab189dcc966478723fc3ea9. Legacy verifier input cap was 64; verify_original_128.cpp only raises that parsing cap, retaining original integer and complete Brent checks.

The source hashes, every winning proof tree, all permutations and count checks are obtainable with audit_E20_propagation.py and validate_E20_propagation_recipes.py. A closure result is not a worldwide record. All checks and files local only.

## Implementation side note (rank unchanged)

E20_orbit_linear_evaluator.py shows exact orbit-fibre rebase of all d27 forms: 5,616,416 to 3,604,565 additions, output transpose included. The independent raw triangle common-subexpression pass for the sparse-native witness reconstructs all 21,280 pure triangles exactly and counts 2,479,385 additions. B’s full structural compiler is stronger (434,954 actual add/sub + 8,816 scales); no runtime measurement is implied by these counts.
