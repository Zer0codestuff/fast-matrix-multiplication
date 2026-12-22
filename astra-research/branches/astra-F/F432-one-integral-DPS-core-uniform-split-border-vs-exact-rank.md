# One literal integer DPS core separates exact and split border rank on all residue fields

Take the D956 exceptional trace-one exterior array at the signed slopes (r=(1,-1,1)), and let (Tinmathbb Z^{16	imes16	imes16}) be the native 4×4 cyclic matrix multiplication tensor minus those 32 exterior terms. This is the literal D994 residual (1,240 nonzero integer coordinates), not only a tensor with coinciding marginal ranks. Then:
* (mathrm R_{mathbb Z}(T)=17) and (mathrm R_{mathbb F_2}(Tmod2)=17).
* For **every** field K, (T) base changed to K has split Laurent border rank **at most 16**.
* Its ordinary rank is at most 17 over every field by the same exact integral tape. No ordinary lower in other characteristics, geometric lower, or assertion that split border is exactly 16 is made.

This is a fixed residual from a 4×4 FMM layout, not a 48-product integral algorithm for full dense M₄. Split here means that the Laurent arc itself has coefficients in K((s)); the algebraic closure is not needed for the upper.

## Uniformity on the same integral source

The exact integer 17-core is obtained by the same binary seed and four fixed free coordinates of the rank-370 gauge-normalized Jacobian as for F429. At eight bits, rational reconstruction yields small integers. The portable replay ignores reconstruction and directly expands the exact integer factors on every one of the 4,096 full coordinates, against the independently evaluated exceptional projectors. All three raw source comparisons are exact.

For characteristic 0 or an odd prime, re-evaluate the exact D994 16-term Laurent tape using its three per-mode polynomial denominators. Their product has order four with leading coefficient (2^{22}=4,194,304). The Python replay independently multiplies all 4,096 summed numerator polynomials; each is divisible by (s^4), and the ratio of the first relevant coefficient to (2^{22}) is the corresponding coefficient of **this** signed integer residual. Thus any field where 2 is invertible inherits the same split arc. For characteristic two, direct full-array reduction of this signed integral residual equals D961, and therefore F425's separate split 16-slot path applies. The two Laurent paths need not agree across characteristics; the target agrees exactly.

The integer exact lower follows from reduction and F424/F428. The upper over Z extends independently: all eight slope triples in ({1,-1}^3) have full integral rank-17 tapes and each of their binary reductions is the same full D961 residual. The replay verifies all 32,768 ambient coefficients for the eight tapes and exact source projections; each set of 17 factors has maximum absolute value at most three. No claim is made that the eight are mutually inequivalent or that every choice of units admits this same reconstruction. The uniform split-border proposition is asserted for the signed triple (1,−1,1) verified against D994.

Replay: `python3 f432-replay/verify_F432_uniform_split17.py`. The output JSON includes all eight ambient witnesses and their literal residual data. F425's independent binary Laurent source and F424/F428 lower/upper are separately replayable. Relevant pins are the D956 projector source, D994 polynomial core, and D961 binary ambient source. None of the discovery heuristics is needed to verify the witnesses or the limit.
