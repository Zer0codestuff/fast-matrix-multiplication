# C917 · Coupled affine banks and positive-characteristic trace tapes

Use B's coupled-bank polar intercept and refined inverse-fibre tower,
audited locally, plus the same prime-power trace tape and globally
staged mixed-prime embedding as C915. Then over **every fixed positive
data characteristic**:
- binary label fields $Q=2^m$: width $w\le Q^{1/290}$;
- ternary label fields $Q=3^m$: width $w\le Q^{1/710}$.

In both cases m can be any sufficiently large integer, and the number
of ordinary exact ordered products is $Q^3+O(Q^{3-\eta})$ for some
fixed $\eta>0$. These are prime-subring scalar coefficient circuits
and do not give $O(Q^3)$ total operations or a characteristic-zero
extension. If the binary label prime and prime-power data
characteristic align, the binary width can be $Q^{1/270}$.
Do not compare this as a stronger **signed all-rings** theorem than
B's different $1/550$ and $1/1500$ ranges.

## Three multiplicative pieces are conditioned on the same label

Let $z$ be a relative label in systematic coordinates, $c_z$ its
codeword, and $t=\operatorname{wt}(z)$. The number of
ordinary physical coordinates eligible for this relative label,
one fixed offset, and the uniform projected type constraints is
at most $Q^3 s_0^{-\operatorname{wt}(c_z)}$. Here
$s_0=16$ in the binary geometry and 729 in the ternary geometry,
even when the latter uses two total roles per coordinate (only the
one determined role is constrained to be zero).

For binary labels the number of offsets at that z is at most $2^t$
by B's polar intercept. For mixed data prime the number of possible
private relative field labels is also at most $2^t$: signed digit
differences of $0,1$ are at most two per changing coordinate. Use
their product as an upper estimate, not independence. For ternary
physical labels the fixed offset count at given z is one; the number
of possible private field labels is at most $3^t$, including the
encoding of ternary symbols as 00,01,10 when the trace field is binary.
The number of possible shifted evaluation indices is $q'$, the same
field size in all physical matchings once the heights are chosen.
The number of fixed globally chosen collision-removal stages is a
constant and multiplies both bounds by at most a constant.

Thus the two mixed-prime bank fractions are bounded by
$$
   O\!\left(q'\sum_{z\ne0}(4/16)^{\operatorname{wt}(z)}
                  16^{-\operatorname{wt}(h(z))}\right),\qquad
   O\!\left(q'\sum_{z\ne0}(3/729)^{\operatorname{wt}(z)}
                  729^{-\operatorname{wt}(h(z))}\right).
$$
Here $h(z)$ is the parity word after the d systematic input coordinates.
Independent random parity columns and conditional expectations allow
deterministic choice with these sums at most
$$
   ((1+4/16)^d-1)(17/32)^{n-d},\qquad
   ((1+6/729)^d-1)((1+2/729)/3)^{n-d},
$$
respectively. The generator is injective by its systematic block.
This estimator avoids overbilling a union of types times a union
of offsets times a union of private labels. No three-way independence
is assumed. A relative factor depends only on the physical endpoints,
the actual private difference and the shifted evaluation label; two
stages with a different factor profile receive distinct stage keys.

## Uniform width and slack

Trace private tapes permit any target width exponent $.98$ relative
to $k=p_{\rm label}^d$, by first choosing a fixed admissible R large
enough. The helper shadow exponent δ is then fixed (depends on
characteristic power and R). Choose $1<\lambda<1.01$ sufficiently
close to 1 that $\lambda(1-\delta)<1$, and take
$q'\asymp k^\lambda$ in the mixed prime embedding. The finite
number of stages and helper dimensions yield a uniform negative
power saving in the private overhead per target. The order of
choices is necessary; the argument does not require numerical
largeness of δ.

Binary choose $d=\lfloor .40n\rfloor$ with $n=\lfloor.7g\rfloor$.
The bank exponent in n is at most
$.40(1.01+\log_2(5/4)+\log_2(32/17))-\log_2(32/17)
 <-.014$. The width exponent is eventually at least
$.98\cdot .40\cdot .7\cdot 4/315-o(1)=.0034844\ldots>1/290$.
Ternary choose $d=\lfloor .49n\rfloor$ and $n=2g$ as in refined
tower. Writing $\tau_3=1-\log_3(1+2/729)$, the bank exponent
is at most $.49(1.01+\log_3(1+6/729)+\tau_3)-\tau_3<-.010$.
The width exponent is at least
$.98\cdot .49\cdot 2/676-o(1)=.0014207\ldots>1/710$.

For aligned binary prime, choose admissible d within a bounded
distance of .43n (keep the same parity-column argument, no RS parity
condition for the trace tape). A single additive tape labelling maps
each $\Delta v$ to one field label, so remove the second
factor $2^{\operatorname{wt}(z)}$ and set $q'=k$. The bank
then matches B's original coupled binary estimate and
$.98\cdot.43\cdot.7\cdot4/315=.0037457\ldots>1/270$.
Aligned ternary primes need no narrower printed width than mixed
for this conservative set of constants. CRT extends the mixed
result to every fixed positive composite characteristic by zero
padding the lists of component gates, as in C915. Fixed means
the data characteristic cannot grow with Q in these statements.

The claims combine previously separately audited relative trace and
masked routing lemmas; only the per-label triple product of prices
and the slack calculations are new here. A mixed-label finite fixture
is optional and would test the literal key reuse, not replace the
asymptotic proof.
