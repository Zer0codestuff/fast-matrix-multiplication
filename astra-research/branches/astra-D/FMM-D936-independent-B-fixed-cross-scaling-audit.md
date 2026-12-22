# D936 — independent audit of B's fixed cross scaling

Scope: §2 only of B's `MASKED-FMA-ALL-P-FIXED-COEFFICIENT-TWO-CALLS.md`, pin `5df3a1c4dbadef1fb449d271c274693a1894cfe93b3a6f678d133a0245cd0a47`. Rechecked symbolically; no second circuit replay or lower-bound audit.

**Pass (precision first, stated number model).** The two mixed terms are (T(X_L,Y_H)) and (T(X_H,Y_L)). Independently exponent-shifting each term's legs by reciprocal powers of two preserves both terms exactly, even in the uncoupled physical banks and mask. The hardware model here is same-precision ideal binary RNE with unbounded exponents; no underflow/overflow or finite-format claim. The shifts are exact on the stored arrays and independent of precision when (C) is chosen before the limit.

Let (S=C^{-1}+CBu). Every input to the homogeneous cross circuit is bounded by (S). Induct separately over the two linear encodings, the paired products, and the linear decoder: the operand errors are (O(uS)), product/decode errors (O(uS^2)), with shape- and circuit-dependent bounds; the coefficientwise no-offset assumption matters here. An explicit expansion gives
[
 K uS^2=(K/C^2)u+2KBu^2+KC^2B^2u^3.
]
Thus for fixed (C), the ((K/C^2)u) term is not discardable as (O(u^2)). The actual cross word is nonetheless (O(u)) at fixed shape because its exact target is (O(u)). Adding the correction tail has only (O(u^2)) additional rounding; the pre-round arguments of the coarse private FMA and final rounding differ from the stored exact target by (O(u)), so each separately contributes at most (u|T_e|+O(u^2)).

For the stated independent stored uniform inputs, target RMSE norm tends to (sqrt{Ew}/3). A deterministic per-coordinate error term ((K/C^2)u) gives relative RMSE coefficient at most (3K/(C^2sqrt w)). Hence ((K/C^2)lezeta/6) gives at most (zeta/2), with no independence assumption on the actual RNE errors. To certify uniform onset, the pinned polynomial norm/path assumption is needed separately, as is a lower bound for the stored-input second moment (it follows uniformly from (|mathrm{RN}_p(X)-X|le u) for the stated input box); no onset follows from a merely fixed-size (O(u^2)) assertion. This audit leaves B's separate polynomial source certificate and no-FMA lower untouched.
