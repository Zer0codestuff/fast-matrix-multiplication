# C audit: ordinary divisors and chosen AA place with genus overshoot

**PASS (§§1–2 of RR-ORDINARY-DIVISORS-AND-GENUS-OVERSHOOT.md).**
This narrow audit does not repeat the product palette or tape checks.

Primary-source precision: [Ballet–Pieltant](https://arxiv.org/abs/1409.3440)
Theorem 3.7 states ordinarity of the second GS tower for every prime
power parameter; Lemmas 2.5/2.6 give invariance under constant
extension and inheritance by subfields of the same full constants.
Thus the r0=27 refined levels qualify via ordinary original level
above them, just as binary r0=4 does. For the zero-dimensional
divisor, use [Ballet–Ritzenthaler–Rolland, Proposition 4.3](https://arxiv.org/abs/0906.5216):
it gives degree $\gamma-1$ for p-rank $\gamma$, equal to
genus g in this ordinary situation. Ballet–Pieltant's text of
Corollary 2.4 appears to omit 'ordinary'; Intro, Corollary 3.9
and the actual primary divisor result do not claim the general
nonordinary g−1 assertion. No consequence here depends on that
overbroad wording.

For $C=(m+g-1-h)P_\infty$, $h=\lceil3\log_p m\rceil$,
Riemann–Roch gives $\ell(C)=m-h$ in the checked ranges.
Any nonzero f therein vanishes at $O(1)$ degree-m places
(as zeros have total degree at most $\deg C=O(m)$).
Thus at most $O(Q/m^3)$ candidates are ruled out; the total
number is $(1+o(1))Q/m$ by the Hasse–Weil proper-divisor
estimate uniformly at $g=O(m)$. This finds E with injective
C-evaluation; E is not the rational pole for large m.
The weak approximation is on the function field valuations:
prescribe $v_P(f)=-(D+\mathcal R)_P$ at the finitely many
role and E places to make the representative
$B=D+\mathcal R+\operatorname{div}(f)$ disjoint there.
Then $A=C-B$ is likewise disjoint. The kernel of B's
role evaluation is $L(B-\mathcal R)\cong L(D)=0$;
the dimension lower G makes this an isomorphism.
A/C evaluation surjectivity follows by RR subtraction at
degree $m-2G-h>2g-2$. Non-nesting is harmless: to test
E-injectivity on A or B, multiply a nonzero f by a nonzero
function on the other side (spaces have positive dimensions);
the product is regular at E, nonzero in $L(C)$, hence
cannot vanish there. E- and role-evaluations commute with
the literal product from A·B to C, not with arbitrary
linear extensions to the field. Thus the fibre dimension
and codimension $c=2G+g+h-1$ are correct.

The overshoot choice uses the *first* genus at/above the
target, before pricing n independently of that overshoot.
Binary, $c/m\le7.94/24.1+o(1)<1/3$ and
$d/(2m)\ge.437(.74)/48.2-o(1)>1/150$.
Ternary, $c/m\le54.63/165+o(1)<1/3$ and
$d/(2m)\ge.466(4.3)/330-o(1)>1/166$.
Both have fixed linear slack in $2G+2g<m$;
$G<m$ for the union-size requirement. The supply ratios
.75 and 26/6 exceed .74 and 4.3 respectively. All
integer rounding errors and h are asymptotically dominated
by the strict margins.
