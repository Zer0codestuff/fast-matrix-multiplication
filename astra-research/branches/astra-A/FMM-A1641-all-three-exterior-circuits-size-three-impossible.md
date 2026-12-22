# A1641 — No completion with all three exterior circuit supports of size three

Scope: A1463's necessary local rank-14 completion U of the active 21-product six-square core. The all-three-size-three exterior branch is excluded over characteristic zero. Neither rank 152 nor general impossibility is established.

A1636/A1637 narrowed three size-three supports to two five-slot patterns, and A1640 excluded the pattern with two common slots for all parameters. The remaining pattern has one triple-shared slot j, pair-only slots t (AB) and u (BC), A-private p, and C-private q. No other sharing. We now compress that five-atom *inner* partial sum to at most four, contradicting minimality of C14.

## Physical normalization and paired identities

Normalize the nonzero exterior factors in each term to coefficient one, absorbing scalars in the inactive leg of each double-exterior term and in the paired factors of each private term. At the triple slot the total scalar is one by the s_A s_B s_C coefficient. Write the lifted j,t,u atoms as
```
 (X+s_A)(Y+s_B)(Z+s_C),
 (X_t+s_A)(Y_t+s_B) Z_t,
 X_u (Y_u+s_B)(Z_u+s_C).
```
The three mixed exterior contractions say (Y=δ_C L_B), (X+X_u=δ_B L_A), (Z+Z_t=δ_A L_C). Since Y is a nonzero inner factor, δ_C≠0; and neither Y_t nor Y_u lies on L_B, because slot j already occupies that ray and R(C/L_B)=13.

In the s_A slice with the other legs kept inner, the private p dyad is
`L_B⊗(a_C−δ_C Z)−Y_t⊗Z_t.`
Because L_B and Y_t are independent, this nonzero rank-one dyad requires `a_C−δ_C Z=a Z_t`. Thus the original inner p term is `X_p(a L_B−Y_t)Z_t` for some X_p.

For q use the s_C inner slice and (X+X_u=δ_B L_A). Its exact residual is
`L_A(a_B−δ_Cδ_B L_B)+X_u(δ_C L_B−Y_u).`
The vectors L_A and X_u are independent: if X_u were on L_A, then X would also lie there, giving two killed terms under C/L_A. Since Y_u is not on L_B, the rank-one residual forces `a_B−δ_Cδ_B L_B=b(δ_C L_B−Y_u)`. Thus the original inner q term is `(X_u+b L_A)(δ_C L_B−Y_u)Z_q`. This remains valid even when a or b is zero.

In the s_B exterior circuit on j,t,u the trailing lifted A space has rank exactly 2, both in the rank-one and rank-two slice cases (A1564/A1635). The two vectors X+s_A and X_u are independent, since X_u is nonzero inner without exterior component. Hence (X_t=X+x X_u) (exterior coefficient one fixes the coefficient of X+s_A). The s_B slice restricted to the two inner modes A,C then reads
`X(Z+Z_t)+X_u(x Z_t+Z_u)=L_C a_A`.
Here (Z+Z_t=δ_A L_C) and X_u is nonzero. Projecting the C side modulo L_C yields (xZ_t+Z_u∈L_C). Consequently all three of Z,Z_t,Z_u lie in span(Z,L_C), of dimension at most two, for every δ_A,δ_B. Also (X,X_t,X_u,L_A) span at most two because (X+X_u=δ_B L_A), including δ_B=0.

## Exact compression to a 2×2×3 tensor and one atom

Regroup the *same* inner partial sum as
```
 (Y_t−a L_B) [(X_t−X_p) Z_t]
 + L_B [δ_C X Z + a X_t Z_t + δ_C (X_u+b L_A) Z_q]
 + Y_u [X_u Z_u − (X_u+b L_A) Z_q].
```
Brackets denote paired A,C matrices. The first line is already one atom. The sum of the other two lines lies in
`span(X,L_A) ⊗ span(L_B,Y_u) ⊗ span(Z,L_C,Z_q)`;
its size is at most 2×2×3 in all degeneracies. As in A1637, every such tensor has rank ≤3 over the algebraic closure, because any plane of paired 2×2 matrices is spanned by three rank-one matrices (a plane section of the smooth determinant quadric spans the plane, including a tangent section). Thus the original five-term inner packet has rank≤4 over the algebraic closure. Keeping the other nine C terms unchanged contradicts exact rank(C)=14. The regrouping is verified by an independent generic symbolic expansion in the companion A1641 script.

Combined with A1636, A1637 and A1640, this closes every overlap pattern with circuit sizes (3,3,3). Still open are actual completions with a singleton circuit on exceptional ratio strata or at least one circuit of size ≥4. Existing A1564 excludes size two. Next: derive a rank-cost bound for a four-slot circuit where only three slots are used in each pair projection, or extract an incompatibility when two size-three circuits share one or two points with a larger third circuit.
