# Actual RNE: the precision-first RMS lower without product independence

Local follow-up to `MASKED-BILINEAR-ACTUAL-RNE-DIGITAL-TORUS.md` (base technical §§2–3 audited at 407263fe…). Inherits its fixed dyadic binary RNE circuit model, no FMA or input taps on decoder, and §§2–3 geometric-sum and frozen-grid lemmas. This delta handles **arbitrary rational dependencies among the gate products**. No public novelty or practical precision threshold claim.

## 1. Theorem

For any simple mask with E>0 selected outputs and lane width w, take independent standard Gaussian coordinates, rounded to p-bit stored inputs. For any fixed exact dyadic bilinear formula of r nonzero paired products, denote by d the dimension of their product-polynomial span over Q; d≥E. The physical algorithm actually rounds all fixed dyadic pre- and post-linear operations and the r products, as in the main note. Put u=2^(−p). Then
```
liminf_{p→∞} E||computed−exact(stored inputs)||²/u²
   ≥ δ⁴ w²/(I_ρ d) · [E−r+(1−2δ−4b/3)d]_+²                 (A)
```
for fixed 0<δ<1, 0<b<1/2, and I_ρ=8/[b(1−4b/3)]. In particular, take b=1/16 and δ=1/16 so I_ρ=1536/11 and (A) gives
`δ⁴ w² [E−r+(19/24)d]_+²/(I_ρ d)`.
For r≤5E/4 this is ≥ (13/24)² δ⁴ E² w²/(I_ρ r). More generally when r≤(2−ε)E, choose 2δ+4b/3≤ε/2 and get a positive c_ε sqrt(Ew/r)·u relative RMS lower. Thus when r/E→1 and w grows the actual RMS cost is Ω(u sqrt(w)), **without** an irredundancy assumption. Quantifiers: fixed circuit and dimensions, p→∞ first; uniform constants but no uniform precision onset. The ideal exponent-range model and arbitrary fixed dyadic linear circuits are as before.

## 2. Split the digital torus with dependent gate measurements

Choose d independent q_i (index set I), and write the other exact nominal polynomials q_j=Σ_{i∈I} λ_{ji} q_i. All λ are rational since the factor coefficients are dyadic. Freeze a compact macroscopic chart and pregate residues as in the main note. For each gate p-dependent exact product before its one RNE, the scaled quantity is M q_i(x_p,y_p)+f_i(x_p,y_p)+O(1/M), M=2^p; f_i is the deterministic, continuous pregate correction on that chart/residue. Fix the base dyadic decoder period L guaranteeing even lattice translations for every gate and every downstream wire. Choose integer B clearing all denominators λ; use period BL for independent product phases, and period L for dependent phases. BL need not be dyadic; it is an integer multiple of L and hence still an even multiple of all spacings. If θ_i={M q_i^pre/(BL)}, then the dependent phase is, up to o(1) on its circle,
```
  (M q_j^pre/L) mod 1
 = [ Σ_i B λ_{ji} θ_i + (f_j−Σ_i λ_{ji}f_i)/L ] mod 1.
```
The integer characters here crucially include B. The independent phases are jointly Haar by the digital torus lemma; each dependent phase is a nontrivial integer character plus a conditional constant, so its product ties have limit probability zero. The decoder's positive-probability ties on discrete residues remain exact lookup events.

As before let s_i=2×2^floor(log₂|q_i|) in scaled ulps and Z_i the signed rounding correction, and collect independent coarse symbols K_i modulo BL. Conditionally on coarse symbols, macroscopic inputs, and encoder residue classes, the independent Z_i are independent uniform on [−s_i/2,s_i/2]. Since BL θ_i≡K_i−Z_i mod BL, the exact dependent phases, all dependent corrections, and all original decoder coarse symbols are determined after revealing the s=r−d real measurements Λ Z=(Σ_i λ_{ji} Z_i)_j. Thus the limiting scaled actual error has the form
```
  C_I Z + H(K,ΛZ,macroscopic inputs,encoder residues).
```
This is a conditioning device, not a proposal for a physical decoder. Rewrite the error instead as C_eff Z + H' with C_eff=C_I+C_J Λ by moving C_J Λ Z into the now-known H'. C_eff is exactly the decoder of the *nominal tensor* on just the d basis gates. This is what avoids losing s output directions twice.

All first-moment and conditional computations are performed on the limiting Haar variables, not by asserting that conditional distributions already converge on every discrete p-dependent fiber. The joint phase convergence suffices to pass the real unconditioned local second moments, since frozen rounding corrections are bounded and discontinuous only at the separately uniform product phase tie sets; finite decoder lookup is locally constant as a function of the phases off those tie sets. Gaussian inputs cause no integration obstruction: take compact boxes first and exhaust for this nonnegative lower bound. If a global moment limit is wanted, ordinary fixed-circuit error estimates bound the scaled error by a fixed constant times ||X||||Y|| on the Gaussian sample, also after input storage, so this is an integrable squared envelope.

## 3. Uniform residuals still carry covariance after linear measurements

**Score lemma.** Let V_i be independent with the same absolutely continuous density ρ supported on [−1/2,1/2], vanishing at the endpoints and with finite Fisher score energy I_ρ=∫ρ'²/ρ. For any real matrices U and D, any square-integrable function h(UV), and any fixed orthogonal projection P on output,
```
  E ||P(DV+h(UV))||² ≥ I_ρ^−1 ||P D P_ker(U)||_F² .
```
For v in ker U set S_v=−Σ_i v_i ρ'(V_i)/ρ(V_i), defined at a.e. V. Integration by parts gives E[V S_v]=v, E[h(UV)S_v]=0, and E[S_v S_z]=I_ρ⟨v,z⟩. The second assertion follows by integrating along v, on whose affine lines h(UV) is constant and the compact joint density vanishes at the ends. For an orthonormal basis of ker U, apply the scalar Bessel inequality to each coordinate of the error. This gives the lemma; it does not require differentiability of h or any regular conditional density on the measurement image. This is a standard van Trees integration-by-parts technique; the application is to the *unseen modular RNE residue*.

For U[−1/2,1/2], split its constant density as a mixture with smooth unnormalized part
```
  g(v) = 1                         for |v| ≤ 1/2−b,
       = ((1/2−|v|)/b)²           for 1/2−b < |v| ≤ 1/2.
```
Set a=∫g=1−4b/3, ρ=g/a and leftover density (1−g)/(1−a). The score mean and cross identities hold for this piecewise C¹ density, with no derivative delta term at the matched join. I_ρ=8/(ba) exactly. Use independent hidden mixture labels for each V_i=Z_i/s_i, and reveal these labels and values of the leftover positions. This never changes the original Haar marginal. Also reveal V_i at any Gaussian-small gate: call i poor if |a_i(X)|<δ||a_i|| or |b_i(Y)|<δ||b_i||. Each poor probability ≤2δ by the standard-normal density bound; no dependence across gates is assumed. The retained good set J has independent ρ coordinates after conditioning on macroscopic inputs, each K, the labels and disclosed coordinates (before imposing any Λ measurements). If i is good, s_i≥|q_i|≥δ²||a_i||||b_i||.

After those disclosures, U=Λ_J diag(s_i : i∈J), and the still-hidden part of scaled error is D V_J+h(U V_J), where D=(C_eff)_J diag(s_i). Let P project orthogonally to the complement of both the span of effective decoder vectors of omitted basis gates, and D(row U). Its codimension is at most (d−|J|)+s with s=r−d. P is fixed before sampling good coordinates; it can depend on macros/labels, but not on the values of hidden V_J. Since P D kills row U, the score lemma yields I_ρ^−1 ||P D||_F² as lower, also for the original unprojected error. Conditional H' includes the entire actual decoder nonlinear lookup.

## 4. Energy ledger and constants

Since excluded basis gate decoder columns vanish after P, the projected nominal tensor uses the retained good gates of the basis only. Its squared Frobenius energy is w dim P and its injective norm is ≤1, as in the main note. Thus Cauchy over at most d paid terms gives deterministically
```
  ||P D||_F² ≥ δ⁴ Σ_{i∈J} ||a_i||² ||b_i||² ||P c_eff,i||²
              ≥ δ⁴ w² (dim P)² / d .
```
The natural risk is expected squared norm of error relative to exact stored inputs, not input error. By Jensen, E[(dim P)²]≥[E−(r−d)−(2δ+4b/3)d]_+². (E is the output count here; expectation is written explicitly where needed.) For b=δ=1/16 the loss fraction is 5/24, and when r≤5E/4 retained dimension is at least (1−5/4+19/24)E=13E/24 in expectation. Division by E w yields relative mean-square; d≤r. The exact stored output's expected energy tends to Ew by finite second moments, independence and dominated convergence. The stated Gaussian lower uses only a simple small-ball bound; other isotropic product distributions with comparable small-ball estimates and integrable moments transfer.

### Prior, failure probes, and nonclaims

[Gill and Levit, *Applications of the van Trees inequality*](https://doi.org/10.2307/3318681) is primary prior for the score argument itself; see the main note for rounding prior. No assumptions of stochastic rounding, independent raw errors of dependent products, artificial adversarial noise, or bit-independent mantissas. The step from torus to dependent phases fails if the independent period has not cleared λ's denominators. The product-only projected argument of the main note does not imply this fully rounded result. This proof supplies no result for p-dependent or data-adaptive circuits, mixed-precision circuits providing different input or product precision, full FMA chains, underflow, overflow, or a usable hardware p at which the asymptotic lower already applies.
