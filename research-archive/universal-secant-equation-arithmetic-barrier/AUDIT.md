# Independent proof and verification receipt

28 December 2026. **Verified over the complex field.** Calibrated result significance: **9.0/10**, a fundamental type-separated arithmetic barrier for every nonzero global three-tensor secant equation, independently of its degree. This is not an improvement to ordinary MM exponent, an ambient-superlinear circuit lower bound, a tensor-rank lower bound for a particular matrix multiplication tensor, a bit-complexity claim, or an adaptive rank-decision lower bound.

## Exact independent clean build

The three Lean proof payloads and original build script were frozen and independently rebuilt from source. Lean reported version 4.38.0-rc2, commit `f0762daa887268d43a6198ba4c4eed7f8e3ad59b`; the actual pinned Mathlib checkout was `bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04`. The build exited successfully; no errors, sorry, admit or nonstandard axioms. The fresh output directory was separate from the earlier candidate outputs. The build log hash was `064541ffc2b95bfa6360bab91bd439dfc3a76ad72497f9fc989c419535b58732`. The log itself and generated files are not distributed.

The seven transitive `#print axioms` checks returned exactly `[propext, Classical.choice, Quot.sound]` for each:

* `SecantArithmetic.projection_cover`
* `SecantArithmetic.computes_iff_formal`
* `SecantArithmetic.rankLE_iff_cp`
* `SecantArithmetic.mul_barrier`
* `SecantArithmetic.add_barrier`
* `SecantArithmetic.universal_secant_mul_lower`
* `SecantArithmetic.universal_secant_add_lower`

The source payload hashes, unchanged after the independent build, are:

```
c49e8b966ab7735a94d7bbd1747b25ab31f777a1ce4f0eed98bbbfa6dbfc1293  Projection.lean
1ed74974a21baabfd6f33afdf6c76c9968d8ddc05458270b75cc94f3b035ef3d  Tape.lean
046656cf1ae4cab68e56e9776fbe5f5bd68a204ffe730cea6372fa19d639177f  Barrier.lean
c306e428d95d81bf3cf22f3383251b18ae90c267e72c8d086cafb4e29d8805ba  build.sh
```

The original candidate manifest SHA256 was `1b4557a67b071d2e536bc1673018af6113ad33e60df7558e4d9a79986a302149`. The only modification to its five payloads for this archive was correcting the bibliographic title of Rojas arXiv:math/0201154v2 in README.md, leaving mathematics and build tooling byte-identical. The refreshed manifest SHA256 is `2571efe3887050d534f8f6b9aa4b5ec8cfac31068fc9686747bb9b3023347823`.

## Statement equivalence and scope

The CP predicate is proved equivalent to a sum over exactly r pure tensor factors, with zero padding. The dependent register tape adds one register per operation and can reuse any earlier register arbitrarily, so it describes a general straight-line DAG rather than a formula. The guard is a polynomial product containing the numerator of the divisor at every division, propagated without cancellation; its nonzero evaluation is equivalent to the tape's actual valid domain. Every register denominator is nonzero on that domain. The direct wrappers require a nonzero polynomial P, a nonzero guard, and the exact cross-multiplied rational-output polynomial identity. Thus the statements concern genuine formal rational computation of P and do not exploit division by zero or function semantics on finite fields.

The nonlinear cost counts explicit products and quotients; any scalar operand that is a formal constant may be replaced by a free scale (or constant) gate, and arbitrary scalar-affine operations can be compiled into free constant, scale, addition and subtraction gates in the nonlinear-count model. The additive cost counts binary additions/subtractions only, allowing arbitrary products and quotients free. The integer theorem bounds are `h^3 < 2*mulCost+1` when `3*h^2 <= r`, and `h^3 < addCost` when `1+3*h^2 <= r`. These give the advertised Omega(r^(3/2)) separate lower bounds.

The projection theorem is actual linear section/surjectivity, not a heuristic Jacobian dimension count. The formal additive proof uses the genuine complex exponential local inverse and polynomial domain-guard argument, not an omitted lattice saturation proof. All dimensions and r are universally quantified in the formal theorem. The formalized field is C, so no all-field Lean claim is made.

## Priority and comparison

The authenticated public main at the time of this audit was `51cc4cfffd4c8f77ee451f5f76be68e361b4d4d1`. Its `results/universal-secant-equation-degree-barrier` explicitly treats equation degree rather than evaluation work; `results/polynomial-rank-detection-linearization-and-secant-equation-equivalence` treats homogeneous linearization and equation/ABP equivalence rather than this unrestricted gate lower bound. The archive's prior ordinary-additive-complexity theorem concerns computing dense products, not universal secant equations.

The classical additive normalization is credited to Grigoriev–Risler and [Rojas, arXiv:math/0201154v2, Definition 1](https://arxiv.org/pdf/math/0201154); see also [Risler, SIAM J. Comput., DOI 10.1137/0214014](https://doi.org/10.1137/0214014). [Ganz, Hexagon 2612.05634v1, Sections 10.1.6–10.3](https://hexagonmath.org/pdf/2612.05634v1) proves hard members in specified local/global generating families and explicitly distinguishes arbitrary individual equations. [ECCC 2026/138 rev.1, Section 5](https://eccc.weizmann.ac.il/report/2026/138/revision/1/download/) concerns high-rank roots-of-unity hitting sets. Neither is a same-scope all-equation type-separated arithmetic lower. A focused primary and authenticated-main comparison identified no equal-scope theorem; this is a bounded priority check, not a guarantee of absolute novelty.
