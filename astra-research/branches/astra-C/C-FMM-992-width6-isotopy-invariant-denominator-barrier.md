# C992 — old width-six 19-product tape: non-diagonal isotopy denominator barrier

Internal negative result. Inputs are the exact 19 Laurent summands replayed in E's F757, first the 11-term Smirnov corner tape with trace-rotated orientation, then the 8-term Alekseev–Smirnov corner tape with its specified row embedding. This **does not** exclude geometric border rank 19 in a bad characteristic, a different rank-one decomposition, or a more general perturbative change of the final tensor map. It rules out merely making the old summands individually integral by a common matrix-multiplication isotopy, even non-diagonal.

Write the three factors of summand j in cyclic matrix form \(A_j:V\to U,\ B_j:W\to V,\ D_j:U\to W\) (D is the transpose of the displayed output coordinate matrix). A common isotopy acts by
\[
 A_j\mapsto P A_j Q^{-1},\quad
 B_j\mapsto Q B_j R^{-1},\quad
 D_j\mapsto R D_j P^{-1}.
\]
It may depend arbitrarily on t over Q_p((t)); the polynomial contraction identities below are unchanged. For a finite subset I of terms and two permutations σ,τ of I, use the integer-coefficient multilinear contraction
\[
   \Phi_{I,\sigma,\tau}
      \big((A_j\otimes B_j\otimes D_j)_{j\in I}\big)=
          \prod_{j\in I}\operatorname{tr}(A_j B_{\sigma(j)}D_{\tau(j)}).
\]
Each term contributes exactly once in each leg, so this is a well-defined integer multilinear expression in the **summands**, not a requirement that their three separate factors already admit integral balances. It is invariant under the displayed isotopies, and under arbitrary scalar redistribution inside each rank-one product. If the summands in I are integral in Z_p((t)), its value must lie there.

For the literal first published Laurent term,
\[
                 \operatorname{tr}(A_1B_1D_1)=89/42,
\]
constant in t. This alone forbids p=2,3,7. For p=5 take the pair I={1,3}, swapping only their third legs:
\[
    \operatorname{tr}(A_1B_1D_3)=-81/80,\qquad
    \operatorname{tr}(A_3B_3D_1)=-47/112 .
\]
Their invariant product is \(3807/8960\), not 5-integral. These are constant Laurent polynomials, so no change of the approximation parameter (even beyond monomial rescaling) affects them. Common multiplication of the tensor by an approximation-unit with constant term 1 does not repair these constant Laurent coefficients either. Changes outside the exact matrix-multiplication stabilizer can alter the trace pairing and are not ruled out.

## How many product terms must be altered in this repair model?

If only some summands are changed but the others stay frozen up to one common isotopy (and the same parameter substitution), every obstructing invariant whose support consists only of frozen terms still applies. fmm_C992_width6_gauge_invariant_barrier.py (SHA ff936baf7e90988def863bbc5bafc9164c6f10c7a8f6e7dd30f8000efe7b961f) independently enumerates all permutations on support size at most three, takes exact rational Laurent products, and keeps only constant nonintegral contractions. Exhaustive hitting-set search on 19 slots then gives:

| p | offending supports of sizes 1/2/3 | max unchanged allowed by tests | at least changed |
|---|---:|---:|---:|
| 2 | 11 / 111 / 728 | 5 | 14 |
| 3 | 5 / 60 / 464 | 11 | 8 |
| 5 | 0 / 17 / 204 | 15 | 4 |
| 7 | 2 / 31 / 245 | 17 | 2 |

This is a lower bound only on a repair that preserves the remaining individual summands, with no assertion those maxima can be realized by genuine repairs. An entirely valid all-characteristic decomposition is not required to preserve any of these terms. The prime 2 obstruction in particular calls for a substantially different tape, not just replacing a couple of products. Output log SHA fce476c86149cb57eeba5603b9dd858dfaf4d161adf83742075ffd7c5c5acca9.
