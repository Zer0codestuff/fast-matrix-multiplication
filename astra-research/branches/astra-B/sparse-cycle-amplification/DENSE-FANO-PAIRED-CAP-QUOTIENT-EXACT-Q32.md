# An elementary paired-cap quotient inequality and the exact binary q32 ceiling

Let G=F2^L and choose a completely arbitrary h_t:F2^3→G linear in
the role argument (not necessarily t), for every t∈G. For the seven
nonzero roles let Z_a(t)=t+h_t(a), S_a=im Z_a, s_a=|S_a| and
r_a=dim span S_a. Normalize h_0=0 by translation, without changing
sizes. Then for L=5 the minimum possible product of the seven s_a
is exactly 2^15. This needs no support enumeration, determinants,
small-doubling assumptions or objective involving tensor rank.

## 1. Paired physical and functional cap estimates, every L

Let I={i,j,i+j} be a Fano line and H its complementary four-role cap.
Let P=span(sum of the four physical role spaces span S_a, a∈H),
and c=codim_G P. For any b∈I, write b=a+a' for two roles in H.
Hence Z_b(t)+t=h_t(b)=Z_a(t)+Z_a'(t) belongs to P. The three
roles on I therefore all lie in the same quotient fiber t+P.
Their sum is exactly t, as i+j+(i+j)=0 and 3=1 in F2. For every
coset q of P, set m_b(q)=|S_b∩q|. Each of the 2^(L-c)
different t in q must be the sum of an ordered triple with all
three values in those *same* support fibers. A triple has just
one sum, so product_b m_b(q)≥2^(L-c). Hölder (or Jensen on log)
then gives the sharp coarse count
```
                  product_{b∈I} s_b >= 2^(L+2c).               (1)
```
All fibers are nonempty; we did not assume the pairs independent.

Use Boolean scalar functions of t on the other side. V_a is the
span of the coordinate functions of Z_a, so dim V_a=r_a. Let W
be the span of all V_a, and W_H the span on the cap. Any three
cap roles span the fourth as *matrices* since their sum is zero.
Pick omitted d∈H, and stack the other three matrices as a map
from the space with a basis vector e_t per t into the direct sum
of their three physical images. Its rank is dim W_H. The
subsequent addition map of the three physical spaces has image
exactly P, since the omitted fourth image lies in that sum. Its
kernel therefore has dimension sum_{a∈H\{d}}r_a−dim P. The
composite is the fourth role matrix, of rank r_d. Thus
```
                       dim W_H <= sum_{a∈H} r_a − dim P.
```
Any one role b∈I together with three cap roles is an affine basis
of F2^3, since b lies off their affine hyperplane. Consequently
W=W_H+V_b. Combining the two estimates,
```
              dim W <= sum_{a∈H} r_a + min_{b∈I}r_b − L + c.  (2)
```
This is not a change of bases on the selector or an approximation:
the two rank calculations use the same seven physical maps.

For completeness the quadratic functional bound from
DENSE-FANO-ROLE-ALGEBRA-AND-Q32-JET-FILTER.md is
```
              dim W >= L+C(L,2) − sum_{a≠0}(s_a−1−r_a).     (3)
```
Indeed the sum across all eight cube roles of a product of two
role-coordinate functions is zero (Boolean role-degree at most
two); the role-zero term supplies each product t_j t_k and each
t_j. The sum of the seven role-value algebras vanishing at zero
therefore contains the L+C(L,2) independent monomials, and each
algebra contributes at most s_a−1−r_a beyond W.

In particular for **every** line I, the sum of its largest two
physical ranks is at most
```
             sum_{a≠0}(s_a−1) − 2L − C(L,2) + c,             (4)
```
where c <= floor(log_2(product_{b∈I} s_b / 2^L)/2) by (1).

## 2. At q32 no violating size profile remains

The independent all-L result
DENSE-FANO-TWO-POINT-ROLE-UNIFORM-CEILING.md already handles
any role of size 1, 2 or 3 (strictly for size 3). Assume all
seven sizes are at least 4 but their product is <2^15. Every
line product is then <2^15/4^4 = 128. At L=5 equation (1)
forces c=0 for every complementary cap.

Also sum(s_a−1)≤24: whenever two integers x≤y both exceed
4, replacing them by x−1,y+1 keeps their sum and reduces their
product; iterating moves all excess into one coordinate. With
total sum≥32 the resulting product would be at least
4^6*8=2^15, impossible. Equation (4) now says each line's
largest two ranks sum to at most 4. Every rank is at least 2
(as four distinct points including zero require rank≥2)
and every role lies on a line. So all ranks must be exactly
2, hence all sizes exactly 4. But then sum(s_a−1)=21 and (4)
would give a top-two sum ≤1 on each line, contradiction.

The bound is attained by choosing any nonzero binary linear role
functional f and taking h_t(a)=f(a)t. Exactly three nonzero roles
retain all 32 values and the other four retain just zero.
No external novelty, unrestricted FMM, or arbitrary-q conclusion
is asserted. This is the complete q32 obstruction for the exact
nonlinear Fano product-size metric, strengthening the previous q16
closure and superseding the q32 jet and simplex partial filters.

A redundant finite replay is fano_q32_paired_cap_quotient_filter.py
and FANO-Q32-PAIRED-CAP-QUOTIENT-FILTER.json. It checks all eight
maximal q32 caps of minimum four (and all contained actual sizes);
the elementary proof above needs neither the profile count nor the
Hasse/Plücker filters appearing in that script.
