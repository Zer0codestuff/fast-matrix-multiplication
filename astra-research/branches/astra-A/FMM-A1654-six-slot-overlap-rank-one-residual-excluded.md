# A1654 — The six-slot (3,3,4) pattern forces (3,3) and an independent two-dyad residual

Scope: remaining six-slot pattern of A1652. Here I_A={j,k,a}, I_B={j,k,b}, I_C={j,k,p,q}. The first two circuits have one private each and the four-slot circuit has two privates. No claim closes the residual branch or the general six-square problem.

At the two common slots normalize each exterior factor to coefficient one and use outer weights τ,σ (τ+σ=1, τσ≠0). Let the weighted inner means be (ar X,ar Y,ar Z), and differences (X',Y',Z'). All three mixed exterior contractions come only from j,k, so
`bar X=δ_B L_A, bar Y=δ_C L_B, bar Z=δ_A L_C.`
Each L and its difference are independent by A1642 (neither of the two common inner factors can lie on L). Put t=τσ.

In the C exterior slice with A,B kept inner, the private p,q contributions are a nonzero dyad-weighted sum equal to
`L_A(a_B−δ_Bδ_C L_B) − t X'Y'.`
If this residual had rank one, the full lifted paired residual on the p,q slots would be the same matrix, since neither of these slots has exterior A or B. Rebase that two-slot packet to include the residual as one dyad, using the rank-one replacement identity of A1643. This preserves the tensor with 14 terms and leaves only one of p,q exterior-active in C, while neither becomes exterior-active in A or B (both paired factors remain entirely inner there). Its C circuit now has size three and the other two remain size three, contradicting A1641. The residual cannot be zero, since X' is independent of L_A and t,Y' are nonzero. Thus it has rank two, exactly when (a_B−δ_Bδ_C L_B) is independent of Y'.

If the C circuit had the A1644 profile (4,2), its full trailing lifted B-space would be spanned by the two common B factors (independent since (Y'≠0)); its purely inner line is therefore exactly (Y'). Both private B factors would lie on (Y'), so the residual would be rank one, impossible. Thus C has profile (3,3); its two private A factors span exactly span(L_A,X'), and its private B factors span exactly span((a_B−δ_Bδ_C L_B,Y')) by rank two of the residual. These are simultaneous requirements, not independent quotient choices. The two private terms must remain supported across these two paired bases. Their quotient leading A ray for A1647 is precisely (\overline{X'}).

The remaining six-slot pattern has this independent residual; there is no assertion that the corresponding six-product inner packet necessarily reduces. The other residual (3,3,4) shape has a distinct genuine rank-five local exceptional stratum documented in A1653.
