# Characteristic-seven repair of the old width-six upper

Replace precisely two singular terms in the published 11-product corner tape; the remaining nine terms and the 8-product corner reduce without changes. This is a geometric border upper, not an ordinary 19-product identity. See the [exact tape](../replay/width6-f7.json) and replay.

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

Primary antecedents: [Smirnov, DOI 10.7868/S0044466915040171](https://doi.org/10.7868/S0044466915040171), pp. 552–553, and [Alekseev–Smirnov, DOI 10.4213/spm47](https://doi.org/10.4213/spm47), Theorem 2.
