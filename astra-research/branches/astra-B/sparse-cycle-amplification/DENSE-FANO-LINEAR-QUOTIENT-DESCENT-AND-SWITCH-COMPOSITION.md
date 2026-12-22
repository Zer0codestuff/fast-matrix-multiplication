# Linear-quotient descent for the Fano support and entropy ceilings

Suppose a proper physical subspace P⊂G is invariant under the
linear part of a selector and contains its nonlinear variation,
in the precise sense that each quotient map factors as
```
                   Z_a(t) mod P = M_a(t mod P),
```
where M_a is linear (common affine translations can be removed).
The quotient roles form the same *linear* selector, since the
role-zero map is the identity and role dependence is affine.
This assumption is often easier to verify by writing h_t(a) as
a linear form in t plus a nonlinear residual with image in P,
and checking the linear maps preserve P. It is not assumed of
all selectors.

For the whole-space support objective, write ̄S_a=im M_a and
m_a(v)=|S_a∩(v+P)|. On every coset q of P, translate by some
t_q and translate each role by its value there. The restricted
maps are a selector on P. If the support bound on P is known,
```
                  product_a m_a(M_a q) ≥ |P|^3.
```
For q uniform, each M_a q is uniform on its own image. Taking
logs and applying Jensen inside each image gives
```
       log (product_a |S_a| / product_a |̄S_a|)
       ≥ sum_a E_q log m_a(M_a q) ≥ 3 log |P|.
```
The determinant rank bound gives product_a |̄S_a|≥|G/P|^3
on the linear quotient. Thus the original exact support bound
follows. In particular every switch arrangement admitting a
linear quotient with core dimension at most five is excluded,
independently of the size of the full space or the degree/number
of Boolean nonlinear features. Earlier proper-cap descent is a
special quotient whose roles are zeros or the identity.

The entropy analogue uses no uniformity: since Z_a mod P
factors through T mod P, the chain rule gives
```
 H(Z_a) ≥ H(M_a(T mod P)) + H(Z_a | T mod P).
```
Apply the finite rank-to-entropy principle of
DENSE-FANO-DIAGONAL-ONE-NONLINEAR-SWITCH-CEILING.md to the
linear quotient (all subspaces get the determinant rank bound),
and the entropy theorem on P to each conditional distribution.
This proves the original entropy inequality if it holds in core
dimension dim P, now unconditional for dim P≤2 by the exact
four-atom certificate. More generally the quotient need not be
linear if it is already known to satisfy the desired entropy
inequality for the given marginal law. For support, quotient role
uniformity on each image is needed for the given Jensen proof.

A separate triangular composition: split T into physical blocks
T_1,…,T_k in an order. In block i choose a diagonal selector plus
one scalar switch E_i that is a function only of T_1,…,T_i.
The blocks' diagonal choices and switch directions are arbitrary.
Use the chain rule per role and condition each block output on the
full preceding input blocks instead of just their role outputs,
which are deterministic functions of those inputs by causality.
Apply the one-switch theorem in each conditional law. The block
sum is at least 3 H(T_i | T_1,…,T_{i−1}); summing proves the
sharp entropy bound. Thus stacking many nonlinear scalar switches
causally still cannot beat the selector. No bound is claimed for
cyclic dependence between distinct switching blocks.
