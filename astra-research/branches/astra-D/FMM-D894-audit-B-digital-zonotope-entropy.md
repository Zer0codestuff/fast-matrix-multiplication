# Independent scoped audit and constant refinement: actual-RNE zonotope entropy, §§3/4

B source SHA d66fbad66bf20879841ba3e667d428c2486cbe5df8becf05e9215e1812b4b7bf0a. PASS on §§3–4 conditional on C's separate verification of unwrapped-bin cardinality and phase interface (§2). This uses the same fixed dyadic bilinear-plus-linear pipeline, Gaussian inputs, precision first, and no FMA or finite p claim.

The macroscopic basis selection is handled without biasing V: bad physical gates are counted among all r, so they bound bad selected basis gates pointwise. Markov at δ=1/(32γ) gives event mass at least 3/4 with at most E/4 bad gates. The n-dimensional projection kills the bad *effective decoder* columns. For any k-dimensional subprojection the squared target Frobenius norm is wk, injective norm ≤1; s_i≥δ²||a_i||||b_i|| on retained factors. The exact projected decomposition and Cauchy over d terms give the lower δ⁴w²k²/d. Apply it to the n−m+1 smallest output singular directions: their total squared singular value is at most that count times σ_m², hence σ_m²≥δ⁴ w²·3E/(8d) at m=ceil(n/2). No projected direction needs to be a coordinate line. Both projections depend on macros, not on V or M.

Conditional on macros and K, the m-dimensional uniform cube contribution selected by Cauchy–Binet has entropy its log absolute minor determinant (input cube volume 1). Adding the independent remaining contribution and conditioning on it proves the entropy lower. The full-dimensional Y density and all positive-mass conditional densities are bounded with compact support, so ordinary finite differential entropy applies. The information cost of finite M is ≤log N exactly; translating by the actual conditional lookup does not change conditional entropy. The Gaussian maximum-entropy bound at a fixed second moment plus Jensen proves the displayed risk lower (or use unconditional entropy of the translated mixture). Using binomial(d,m)≤2^d and N≤2^(d+2s) gives d+2(d+2s)=3d+4s≤4r; after m≥3E/8 the exponent in mean square is ≤32γ/3. The displayed c²=27/(512πe·32⁴) checks. Its logarithmic consequence 3/32 is valid.

## Stronger constant under the same verified §2 premises

Let φ=(1+sqrt(5))/2. Directly from the existing determinant-volume formula and each minor ≤1,

    N ≤ 2^s Σ_k binom(d,k) binom(s,k)2^(−k)
      ≤ (1+t)^d (2+t^(−1))^s
      = (φ²)^r, with t=φ.

The inequality takes all terms (rather than only the matched k pairs) in a product of two positive binomial sums; it does not demand any additional properties of the decoder or basis. Also use binom(d,m)≤(ed/m)^m, paying only a polynomial factor in γ after dividing the entropy by m.

For fixed 0<η<1/2, choose δ=η/(8γ). Markov gives macro mass ≥3/4 with ≤η E bad gates. Retain n≥(1−η)E output directions and take m=ceil((1−η)n), so m≥(1−η)^2 E and the trailing k=n−m+1≥η n. The same spectral argument gives σ_m²≥δ⁴ w²η(1−η)E/d. Substituting these into the previous exact entropy inequality, taking expectations on the good macro event and RMS, gives

    liminf_p RMS / (u sqrt(Ew))
      ≥ c η^(5/2) (1−η)^(5/2) γ^(−3) sqrt(w)
        · 2^[− log₂(φ²) γ/(1−η)^2]

with universal c>0 (e.g. c=sqrt(3/(8πe²))/64). For a bounded normalized coefficient as w→∞, either γ already exceeds a fixed large multiple of log w or logγ=O(log log w). One may take η=1/log₂w (for w large) because p→∞ is still first for each circuit. It follows that

    γ ≥ log₂w / [2 log₂(φ²)] − O(log log w)

in this same model, with leading 1/(2 log₂(φ²))≈0.360105. This is a refinement of B's proof, not an unrestricted or uniform hardware lower. The constant above retains one full log-denominator penalty for the finite bins and does not rely on treating their distribution as uniform.
