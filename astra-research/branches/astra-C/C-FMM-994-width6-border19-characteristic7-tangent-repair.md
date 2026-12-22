# C994 — explicit width-six geometric border rank 19 in characteristic seven

Internal, exact scope. This is a new literal 19-product Laurent upper in characteristic 7 for ⟨6,2,2⟩ (equivalently full ⟨2,2,6⟩ by cyclic permutation). In conjunction with the all-characteristic lower F756 it gives exact **geometric border rank 19** in characteristic 7. It is not an ordinary rank-19 algorithm and does not settle the other bad primes 2,3,5. F757's original old upper with denominator lcm 151200 could not simply be reduced at 7; C992 rigorously ruled out any common exact-target isotopy repair of those unchanged products. This construction changes the two relevant summands.

## 1. Two polar products become an honest tangent pair

Use the original Smirnov 11-term corner tape orientation (2×4)(4×2), A11 masked. In that Laurent tape the only 7-adic poles are depth one in the B factors of terms 1 and 2. Multiply both B factors by 7 to form the two integral products \(U_i\) (original summands are \(7^{-1}U_i\)). Write
\[
  U_i=t^{-4}a_i\otimes b_i\otimes c_i \quad(i=1,2),\qquad
  a_i=t^2A_i,\quad b_i=7B_i/u_i,\quad
  c_i=t^2 C_i u_i,\quad u_i=7[B_i]_{41,t^0}.
\]
Both u_i are 7-units (8/3 and 128/27 respectively). All normalized factor exponents are nonnegative. In both reductions over F7,
\[
   \bar a_1=\bar a_2,\qquad \bar b_1=\bar b_2,\qquad \bar c_1=-\bar c_2
\]
as entire polynomial forms, checked coefficientwise, not just as constant terms. Put \(a=\bar a_1,\ b=\bar b_1,\ c=\bar c_1\) and define
\[
  a'=\overline{(a_1-a_2)/7},\quad
  b'=\overline{(b_1-b_2)/7},\quad
  c'=\overline{(c_1+c_2)/7}.
\]
Exact expansion before reduction gives
\[
              \overline{(U_1+U_2)/7}
                  =t^{-4}(a'\otimes b\otimes c+a\otimes b'\otimes c
                                      +a\otimes b\otimes c').
\]
Here mixed difference terms carry an extra factor of 7. This establishes that the two originally nonintegral products, **as a sum**, have an integral tensor and reduce to a single tangent. It does not claim their individually nonintegral trace invariants disappear.

Take \(d=t^5\) and replace the old two products by
\[
 t^{-4}d^{-1}(a+d a')\otimes(b+d b')\otimes(c+d c'),
 \quad
 -t^{-4}d^{-1}a\otimes b\otimes c .
\]
Their sum is the desired tangent plus terms divisible by t (because their error starts at \(d t^{-4}\) and all factors are regular). The other nine summands of the 11-product corner tape reduce directly. The old 8-product corner only has powers of 2 in denominators, so it too reduces at 7. Compose the leaves by F757's trace permutation and complementary shared long row (5,6,1 on the 8-leaf) to get the full width-six tape, no masks.

## 2. Artifacts and independent exact replay of construction

- C-FMM-994-width6-border19-F7.json SHA f238686babb1da20e222b2515acff48ff58ff97bcd7cbcb258558d58b5ce84e0, literal integer coefficient lists modulo 7.
- fmm_C994_width6_integral_at7_tangent_repair.py SHA 2e77acf4a9a0cd7b24705ef5626b141a0bfa3f5eb10fd9c06401a7d3083e731d (imports the existing read-only F757 primary transcription; verifies both corner orientations and the full exact Laurent leading target).
- C-FMM-994-width6-F7-tangent-repair.log SHA 4a825ee87fba846a2f7fb62fbb567a71d2ee900664530f91218295e891e1d037. Full leading tensor: 599 ordered Laurent contributions, every one of the 274 raw negative occurrences cancels in the combined coefficient array, all 24 leading monomials exact, and 151 nonzero coefficients have positive order.

Primary antecedents for the tapes used are Smirnov DOI [10.7868/S0044466915040171](https://doi.org/10.7868/S0044466915040171) pp. 552–553 and Alekseev–Smirnov DOI [10.4213/spm47](https://www.mathnet.ru/eng/spm47) Theorem 2. This claim is the explicit finite-difference repair and exact field scope, not priority over all possible prior constructions.
