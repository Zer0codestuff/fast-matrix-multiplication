# C1142. Additive generator weights constrain the remaining head-one double-pole octonion residue

At the real octonion P=2m boundary with common head rank one, the only surviving residue type from C1139 is C1135 Type II. Its three minimal radical generators can be assigned positive integral filtration weights a≤b≤c with

    a+b+c≤m,        {s_2,...,s_7}={a,b,c,m−a,m−b,m−c} (multiset).

In particular s_2+s_3+s_4≤m. If m=3, the only possible Smith list is (0,1,1,1,2,2,2,3). Combined with C1141 this yields a non-effective uniform gap P≥(2+δ(η,θ))m whenever one mode satisfies s_2≥η m and s_2+s_3+s_4≥(1+θ)m (fixed η,θ>0). The threshold restrictions extend verbatim to the coarsened valuation field in C1141. No claim is made for undetected charts or real border rank 18.

## 1. Filtered Frobenius duality and the type-II top generator

Use the unital order W of C1135, inside the ambient integral real composition algebra obtained by unit multiplication isotope. The quotient A=W/εW carries the descending ambient-valuation filtration: F_{≥s} is the image in A of order elements with ambient coordinate valuation at least s. In a Smith basis the graded weights are the original s_j. The unit maps in the unitalization are ambient similarities by units, so they preserve ambient valuation exactly and the multiplicative inequality F_{≥u}F_{≥v}⊂F_{≥u+v} holds. Anything of ambient order >m reduces to zero, since ε^{>m} times the ambient unit lattice is in εW. There is one top line Z=F_{≥m}; the radical is N=F_{>0}. Use the perfect product functional of C1135 §2, nonzero on Z. Its restriction to N products gives the symplectic form Ω on H=N/Z, with form value zero when two filtration weights sum to more than m (the product itself then vanishes). By the common reflection-symmetric Smith list, the dimensions match exactly, so (F_{≥s} H)^⊥=F_{>m−s} H for every level s.

In Type II, D=N²/Z is Lagrangian in H, and Ω identifies D with the linear dual of H/D. Give D the induced subspace filtration and H/D the image quotient filtration. The annihilator in D of the image of F_{≥s} H is D∩F_{>m−s} H by the previous exact equality. Thus the weights on D are the reflected weights m−a,m−b,m−c of the three quotient weights on H/D; taking an adapted basis to D and its quotient yields the stated six-weight multiset. The quotient H/D is N/N². Lift any adapted quotient basis to radical vectors x_1,x_2,x_3 with those orders. The explicit Type II table (equivalently its nonzero volume on N/N²) gives (x_1x_2)x_3 a nonzero multiple of z. The multiplicative filtration then forces a+b+c≤m.

For the weaker necessary inequality without identifying any adapted lifts explicitly, the i-th lowest positive weight on a quotient of a finite filtered space is at least the i-th lowest positive weight of the ambient filtered space: the image of a subspace of codimension i−1 has codimension at most i−1. So the three quotient weights dominate s_2,s_3,s_4 in order. All arguments only use the order relation on the value group, actual residue lattices, and finite dimensions; replacing powers by elements of those values gives the coarsened version.

## 2. Gap via the same valuation coarsening

A sequence with P/m→2 and the two fixed hypotheses would produce the C1141 exact threshold with common spectrum and s_2≥η>0, hence head rank one. Type I is excluded by C1139 over the ordered residue field; Type II by §1 since s_2+s_3+s_4≥1+θ. This gives existence of δ, not its size. Unlike C1141's single c>1/3 criterion, this includes distinctly staggered spectra with s_2≤m/3 whenever the first three positive exponents overshoot m.
