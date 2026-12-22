# C1072. Full even-width saturation forces a determinantal quadric-jet distance

Let $T=M_t=\langle2,2,t\rangle$ at even $t$ in the F825/F826 scope. Consider a hypothetical primitive length $3t$ arc $T(\varepsilon)=T+O(\varepsilon^m)$ over a complete DVR $R$, $m>0$, with maximal pole $P$. F847/C1071 give $P\ge2m$ and $\nu(\det a_i)\ge m$ for every primitive short factor. Set
$$
 u=P-m,\qquad A=R/(\varepsilon^{P-2m+1}),\qquad \kappa_i=(\det a_i)/\varepsilon^m \pmod{\varepsilon^{P-2m+1}}.
$$
Define the quadratic evaluation submodule $C=\{(q(a_i))_{i=1}^{3t}:q\in A[a,b,c,d]_2\}\subset A^{3t}$, evaluating the *moving primitive* short factors. With Hamming distance over this finite-length ring (different means unequal as entire residues), one has
$$
 \boxed{\quad \operatorname{dist}_{\rm Ham}(\kappa,C)\ \ge\ t.\quad}
$$
This works in every characteristic and does not presume discrete residue-field cardinality or uniform jets. It is a necessary pole/geometry condition, **not** an unconditional exclusion of the arc. At $P=2m$, $C$ is exactly the evaluation code of sections of $O_D(2,2)$ on the reduced quadric short heads, with the specified scalar representatives. At larger poles its jet precision grows with $P-2m$; using reduced heads there would be incorrect.

## 1. Selective rank-one repair

First show that for *any* arc as above there are at least $t$ indices satisfying $\nu(\det a_i)\le P-m$, with the convention that a zero determinant has infinite valuation. Choose a constant physical pivot nonzero on all primitive heads (after harmless residue-field extension, if needed). As in F847 replace each short matrix by a rank-one matrix via a correction $\gamma_i E_{22}$ with $\nu(\gamma_i)=\nu(\det a_i)$, and denote the actual square cross flattening by $F=I+O(\varepsilon^m)$. Weighted physical contractions between every $B$ and $C$ term component are $O(\varepsilon^m)$, including the diagonal, by F826/F832. Removing just the corrections indexed by $J=\{i:\nu(\gamma_i)\ge P-m+1\}$ gives
$$
 F-D_J,\qquad D_J=\varepsilon^{1-m}C_J\Lambda_JB_J
$$
with all pieces integral, $B_J$ carrying the usual pole weighting and $\Lambda_J$ diagonal. Since $B_J F^{-1} C_J=O(\varepsilon^m)$, Sylvester reduction shows $F-D_J$ invertible over the Laurent field: its small determinant is congruent to 1 mod $\varepsilon$. Each remaining correction has cross rank at most one. After *all* corrections the cross rank is at most $3t$, so among the $3t$ terms at least $t$ cannot belong to $J$. This does not rely on algebraic independence of corrections, signs, or rank over an Artin ring.

## 2. Arbitrary perturbed quadric via a common small short change

Let $D(a)=ad-bc$ and choose any quadratic $q\in A[a,b,c,d]_2$; lift it to an integral quadratic. There is a common invertible $G$ on the four-dimensional short space, $G\equiv I\pmod{\varepsilon^m}$, with
$$
 D(Ga)\equiv D(a)-\varepsilon^m q(a)\pmod{\varepsilon^{P-m+1}}
$$
as polynomials. To construct $G$, successively lift its coefficients in degrees $m,m+1,\dots,P-m$. For a correction $\varepsilon^\ell L$, the degree-$\ell$ change is the determinant derivative
$d L_a+a L_d-c L_b-b L_c$ modulo $\varepsilon$, as $G$ is the identity modulo $\varepsilon$. This derivative in the 16 entries of the linear map $L$ surjects onto all ten quadratics: its four displayed coordinate multipliers form a basis, and any monomial is one such multiplier times a linear form. The assertion holds in characteristic two without dividing by 2. Higher nonlinear terms have degree $\ge2\ell\ge\ell+1$. This finite lifting suffices also if the coefficient DVR has mixed characteristic.

Apply $G$ to the actual tape (not merely its reduced points). Its error relative to the **same** native tensor remains $O(\varepsilon^m)$ because $G-I=O(\varepsilon^m)$; pole normalizations and width pairings are unchanged. A term with $\kappa_i=q(a_i)$ in $A$ now has determinant order at least $P-m+1$. Selective repair requires at least $t$ other indices, proving the distance assertion for every $q$.

## 3. Concrete consequences and limits

- No perturbation of the native determinant quadric by $\varepsilon^m$ can pass through more than $2t$ moving primitive centers to precision $\varepsilon^{P-m+1}$, counted term-by-term with multiplicity. At $t=8$, any *17* such incidences already contradict a putative length 24. This strengthens the “at least eight terms hit the first possible normal valuation” statement by allowing arbitrary common quadratic jet subtraction, at every $P$.
- If all centers have a common unit coordinate normalized to 1, any value of $\kappa_i$ in the truncated ring appears at most $2t$ times, by taking a constant times the square of that coordinate as $q$. At the threshold this already rules out a single shared normalized leading determinant on more than $2t$ centers. If different reduced points occur, one can instead use independent evaluations of $O_D(2,2)$, but Hamming distance does not follow just from their count.
- A sufficient geometric obstruction is that the vectors of available center determinants lie in this moving quadratic evaluation code on an oversized subset. No such conclusion has been established for all high-pole arcs, nor ought one assume arbitrary centers admit that interpolation. Duplicated leading rays are not scalar-identical moving points; the ring formulation retains this distinction.
