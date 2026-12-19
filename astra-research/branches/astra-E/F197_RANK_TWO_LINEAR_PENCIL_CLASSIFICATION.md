# Rank-two deformations along an affine matrix line

Let M be rational of rank r≤2 and let M+tΔ have rank≤r generically,
equivalently at every rational t. Choose constant bases so M has
upper-left block I_r and all other blocks zero. In these bases write
Δ in blocks P,B,C,D. First-order rank forces D=0. Taking the Schur
complement over Q(t), the exact criterion is
`C (I+tP)^(-1) B = 0`, equivalently `CP^j B=0` for 0≤j<r by
Cayley–Hamilton.

- r=1: either B=0 or C=0. The whole line preserves the old row space
  or column space as a containment, respectively.
- r=2: again one can have B=0 or C=0. Otherwise CB=0 implies both B
  and C have rank 1 and there is a common inner line
  ℓ=image(B)=ker(C). The second condition CPB=0 is exactly Pℓ⊆ℓ.
  Conversely these three statements give the necessary identities.
  For fixed ℓ all these are linear constraints on Δ.
  Choose ℓ=e_1. In these coordinates the matrix has form

      [1+t p11   t p12   t b]
      [0         1+t p22 0  ]
      [0         t c      0  ]

  with b,c both nonzero. Any t≠0 has the nonzero 2×2 minor
  −t² b_i c_j for some i,j. Thus a *genuinely mixed* rank-two line can
  never itself lower that group's rank, although it might compensate
  a decrease of another group. This holds in every characteristic
  and makes no general tensor-rank claim.

For a fixed grouped tensor with the common factor frozen, F196 first
tests the case without any genuinely mixed group. F197 ignores the
extra flag constraints on the groups it marks as mixed and uses
primitive finite-field reduction to prove obstructions for few mixed
groups. A modular feasible direction by itself proves no rational
move. When the remaining rational space is binary, the displayed
CB and CPB conditions are homogeneous quadratics/cubics and can be
checked exactly by the gcd and rational roots of the univariate
chart plus infinity.
