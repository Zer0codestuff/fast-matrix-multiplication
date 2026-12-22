# Fusion and higher mantissa are exchangeable at the protected-slot lower frontier

Local direct consequence of mixed resource §5 in MASKED-ACTUAL-RNE-FMA-COUNT-LOWER.md. Same precision-first separated-factor dyadic model; r,L=O(E) and uniformly bounded RMS coefficient at input unit roundoff u. Let f be fused data gate count, and k_t⁺=max(0,k_t) for isolated gate extra bit offsets fixed per circuit. Then
```
   Σ_isolated k_t⁺ ≥ (E−f)_+ (1/2) log₂ w − O(E log log w).
```
This concerns extra mantissa bits aggregated across protected slots, not a measured cost per bit or Wallace/FMA hardware. There is no lower on the cost of each specific signed tape's mixed precision strategy.

For integer ∆≥0 let h_∆ be the count of isolated slots with k_t>∆. Radius lemma with fused or high-precision directions disclosed gives, if (E−f−h_∆)/E=η>0, normalized limiting RMS coefficient at least c η³ 2^[ (1/2)log₂ w −∆ − C/η ] (constant r/E and L/E absorbed). Put ℓ=(1/2)log₂ w−∆. For ℓ sufficiently large fixed output-stability constant forces η≤C'/ℓ: if η≥A/ℓ with universal A large enough the exponential contributes at least 2^(ℓ/2) and the polynomial loss cannot bound the coefficient. Thus h_∆≥(E−f)−O(E/ℓ) for integer 0≤∆≤floor((1/2)log₂w)−O(1). Since the sum of nonnegative offsets is exactly Σ_{∆≥0} h_∆, add these inequalities. Sum of 1/ℓ gives O(log log w); the missing O(1) thresholds cost O(E). If f≥E the displayed lower with positive part is vacuous. For no FMA, at least (1/2−o(1))E log₂w total extra product bits are necessary across the family. For all-p, get f≥E−O(E/log w). As always, p-dependent maps or using high bits on stored inputs instead of just product offsets are not covered.
