# One-private exact-decoder architecture cannot be RNE-stable with o(E) shared slots

Local B. Stronger scoped stability obstruction than a named signed tape. Fixed dyadic rounded pregates, isolated p-bit data RNE products, **exact linear decoder**, precision p→∞ first, independent centered bounded continuous inputs with common variance (iid uniform suffices), benchmark on stored inputs. Simple selected mask with E output edges, width w≥2. Each output has one private product whose exact decoder column only feeds that output; all other d slots are nonprivate, with arbitrary coefficients and arbitrary shared routing. Then
```
liminf_p (relative RMS on stored target)/u
    ≥ (E−d)_+ (w−1) / sqrt(48 E w d)       (d>0).
```
Therefore d=o(E) forces divergent RMS/u even when w fixed, without any positivity/support or signed-tape assumptions. d=0 cannot compute the stated width-w target. This does **not** concern the fully rounded entropy model, where an intervening rounded decoder can consult jointly observed residues and need not be exact.

## Remove duplicates without assuming product-phase independence

Group exactly proportional nonzero nominal products. Over the dyadic coefficient field this is rational proportionality. In a class the effective decoder column combines the raw proportional constants. There are g classes and g≥E by output conciseness. Since the total length is E+d, at most d duplicate excess and at most d multi-product classes. Project the output orthogonally with P onto the complement of the aggregate columns from **all** multi-product classes, h=rank(I−P)≤d. The projected nominal tensor keeps the singleton classes only. A surviving private singleton still corresponds to exactly one originally private output, with projected column λ_i P e_i. At most d singleton nonprivate products remain.

For every singleton class the prior rounded-pregate actual torus/sawtooth gives conditional independent raw RNE phase against each distinct proportional class (pairwise Haar is enough); shifts from rounded pregates do not affect singleton circular variance. Thus actual output squared RMS/u² is at least σ^4/12 times the sum of singleton squared atom norms, where raw side variance convention is E[X_i²]=E[Y_i²]=σ² in the stored limit. This holds both without and with any fixed output projection, including the P just selected. Exact decoder is why conditional deterministic pregate perturbations and class phases separate without a finite-label penalty. Multi-product class cross-covariances with singletons are zero as previously proved; their own variances can be dropped, not assumed zero. When projection removes their nominal aggregate columns, any residual numerical noise in their individual decoder columns is likewise harmless to this lower.

## Local rank deficits and projection spill

At physical edge e=(i,j), extract only the w×w input block between row i and column j of the output slice e of the projected tensor P T. It is P_ee I_w exactly: other physical output slices have zero support in this local block. The term from the private singleton naturally owned by e, if present, contributes at most one rank-one matrix there, with scalar λ_e P_ee. Subtracting any rank-one matrix from P_ee I_w leaves nuclear norm at least P_ee(w−1), by the best rank-one approximation in nuclear norm; P_ee≥0. Sum over e to get (E−h)(w−1) deficit.

The local nuclear contribution paid by the remaining nonprivate singleton products is at most
```
 Σ_t Σ_e |(P c_t)_e| · ||a_t,row(e)|| · ||b_t,col(e)||
   ≤ Σ_t ||P c_t|| ||a_t|| ||b_t||
   ≤ sqrt(d · Ψ_nonprivate,P).
```
The middle bound is ordinary Cauchy since G is simple, so each physical pair is counted once and the sum of squared row-col norm products over G is bounded by the unrestricted product of total energies. The final Ψ is the summed squared singleton atom energies.

Other private singleton terms spill onto e only via the off-diagonal entries of Π=I−P: their e≠i coefficients have magnitude |λ_i Π_ei|. Apply the same local Cauchy per such term and then across terms, obtaining spill nuclear mass at most
```
    Σ_i |λ_i| ||a_i|| ||b_i|| ||Π e_i||
       ≤ sqrt(h · Ψ_private).
```
Here Ψ_private uses the **unprojected** private singleton atoms, and Σ_i ||Π e_i||² ≤ h because private owners are distinct. One cannot simply ignore this spill after a generic orthogonal projection.

Let Z denote the lower limiting relative RMS divided by u. The unprojected singleton RNE variance bounds Ψ_private≤12 E w Z², and the same projected variance bounds Ψ_nonprivate,P≤12 E w Z². Indeed output RMS prior denominator tends to σ² sqrt(Ew), and output projector is a contraction. Therefore
```
   (E−h)(w−1) ≤ (sqrt(d)+sqrt(h)) sqrt(12 E w) Z .
```
Use h≤d for the displayed lower. This is purely a deterministic geometry of exact coefficient spans combined with the independently justified per-class actual RNE covariance, not a random n-ary floating error hypothesis.
