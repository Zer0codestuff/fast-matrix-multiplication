# A1564 | Unique exterior circuits cannot have two slots; three-slot circuits force a 3×2 support

Scope is A1463's hypothetical 14-term completion U. In particular C has exact rank 14, each one-line quotient C/L has rank 13, each inner perturbation a_h is nonzero, and the exterior coefficient vectors belong to the three respective one-dimensional projected-pair kernels (A1543). This note is about actual support, not a component ansatz.

In mode A, let I be the nonzero support of exterior coefficients α. In the full B,C modes the s_A slice is the two-product matrix
`M_A = s_B (s_C+δ_A L_C) + L_B w_C`.
Its rank is 1 iff w_C is proportional to s_C+δ_A L_C, and 2 otherwise (w_C≠0). In the rank-one case a_C≠0 forces δ_C δ_A≠0 and a_C=δ_Cδ_A L_C. Thus the two pure factor lines of this slice have nonzero inner parts precisely on L_B and L_C.

There cannot be two original C atoms whose B factors are proportional to L_B, or whose C factors are proportional to L_C: the corresponding one-line quotient would lose both products and have rank at most 12. This simple exact fact rules out |I|=2:
- If M_A has rank 2, the B factor span of the two lifted atoms must equal span(s_B,L_B). Both of their inner B factors would therefore lie in L_B.
- If M_A has rank 1, two nonzero dyads summing to rank one share one factor ray (otherwise their row and column factors are independent and the matrix has rank two). The common ray must be the corresponding ray of M_A, whose inner part lies on L_B or L_C. Again both atoms would vanish in that one-line quotient.

If |I|=1 the slice must have rank 1, and its sole atom has both inner B and C factors on their L lines. Its B and C exterior coordinates are nonzero since the s_B s_C entry of M_A equals 1. Thus a singleton circuit is automatically the common support slot with both others, and demands a_C=δ_Cδ_A L_C.

If |I|=3 and M_A has rank two, let p_B,p_C be the ranks of the three lifted factors in B,C. Sylvester applied to the weighted pair product gives p_B+p_C≤5. We have p_B≥3: equality p_B=2 would again force all inner B factors into L_B. Thus (p_B,p_C)=(3,2) and the C factor span is exactly span(s_C+δ_A L_C,w_C). The B inner factors after quotient along L_B span just one nonzero line, since the rank-three full B span contains span(s_B,L_B); the unprojected C inner span has dimension at most two. The three terms of C in I therefore merge into exactly two terms in C/L_B, by the rank-13 lower bound: their partial projected sum has rank at most 2, and rank at most 1 would give total width at most 12. This gives a physical common-factor packet in C/L_B that must be realized in the same completion, not a free replacement of the rest of the block.

All statements rotate cyclically and hold with arbitrary exterior δ. In particular in the fully inner perturbation chart δ=0, all three slice ranks are 2, so every exterior circuit has support at least 3. Next: classify the merged rank-two packet geometry and couple the three unique circuits when one or more have support 3. No rank152 found.
