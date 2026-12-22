# A1644 — The four-slot circuit has only two rank profiles and forces a further rank-10 quotient

Scope: A1463 local exact 14-term completion U, not a result on full six-square rank. Use A1643 to know its three exterior slices have exactly rank two, A1642 to rule out all L-aligned inner factors, and A1635 for exact rank12 of each double L quotient.

For an A circuit of size k, let p,q be the dimensions of its lifted B,C factor spans. Its prescribed slice is (s_B(s_C+δ_A L_C)+L_B w_C) with rank two. Its column space is span(s_B,L_B), both directions therefore inside the lifted B factor span; if p=2 then every associated inner B atom is L_B-aligned, forbidden. Thus p≥3. Its row space contains the two independent vectors (s_C+δ_A L_C,w_C); in particular q≥2. Sylvester, using each nonzero exterior coefficient as a diagonal scale on these k dyads, gives p+q≤k+2.

In the double quotient C/L_B/L_C, the k inner terms in this packet have factor-span dimensions at most (p−2,q−1) in the two projected modes: the first projection kills both s_B,L_B, and the second kills at least (s_C+δ_A L_C). Their paired bank has dimension at most (p−2)(q−1), so the packet is expressible in at most that many terms. The other 14−k terms remain. Exact rank12 gives the necessary bound
`k−2 ≤ (p−2)(q−1)`.
For k=4 there are only the two possibilities (4,2) and (3,3); (3,2) is excluded. In each, the packet after two quotients has **exactly rank two**, otherwise the ten terms outside give rank≤11. For (4,2) both terms have the same projected C ray, necessarily (\bar a_C), since the lifted C span is exactly the known row space. For (3,3) both terms have the same projected B ray (the image of its lifted B span), necessarily nonzero. Projecting the relevant mode once more along this ray therefore removes both terms, and the resulting further quotient of the fixed 9×8×8 core has rank at most 10.

For k=5 the only allowed profiles are (3,4),(4,3),(5,2); for general k, p=3 forces q=k−1 and q=2 forces p=k. In the latter case the leading lifted factors are linearly independent; a two-dyad splitting inside the paired span would be possible if there were only two distinct trailing rays (group equal trailing factors), contradicting A1643's rebasing principle. Thus a q=2 packet must occupy at least three distinct trailing rays in the actual lifted chart.

Next: classify the further rays on the fixed double quotient that could have exact rank≤10, without a modular-only claim. The further quotient must use the same physical ray required by these profiles, not an arbitrary unpaired exclusion.
