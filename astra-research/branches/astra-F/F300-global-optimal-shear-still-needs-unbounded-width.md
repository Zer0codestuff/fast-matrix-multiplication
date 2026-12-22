# F300 — The globally optimal two-shear Strassen mean still needs unbounded-width orientation

**Main result.** For the full positive two-parameter shear family of D791/F299, the exact Frobenius mean coefficient weight has a **unique global minimizer**. It is an algebraic gauge satisfying
\[
 1.04957492459245\le y_*\le1.049574924592465,\qquad
 0.896963174950376<z_*<0.896963174950548,\qquad
 4.47036670327<m_*<4.47036670329 .
\]
At this **minimizing** gauge, every fixed-width controller, including arbitrary depth-dependent choices and separately redesigned finite-depth schedules, still has a larger worst-output coefficient rate than \(m_*\). Polynomial-width deterministic attainment at \(m_*\) with constant prefactor is possible by F298. Thus optimizing the gauge does not remove the width obstruction. The minimal base is for the stated two-shear family, not a global gauge or FMM record. The result changes no product count and makes no hardware claim.

F299's generic statement is insufficient by itself here because the minimizing pair is algebraically dependent. This note gives a separate exact arithmetic obstruction at its actual algebraic value, not just at nearby rational gauges.

## 1. Strict global optimisation and exact algebraic specification

As in F299 put \(u=2y,\ v=2z,\ w=\sqrt{1+v^2}>1\). The exact mean is
\[
 m(u,v)=A(u)v+B(u)/v+C(u)\sqrt{1+v^{-2}},
\quad
 A(u)=1/u+1/4+1/(4u^2),\quad
 B(u)=u/2+1/(2u)+1/4+1/(4u^2),\quad
 C(u)=(u+1+1/u+1/u^2)/2.
\]
Write \(u=e^s,\ v=e^t\) for the convexity argument. The radical factor is log-convex as the exponential of half a log-sum-exp, and every monomial of \(C(e^s)\) times this factor is positive log-convex, hence convex. All other terms are positive exponentials with nonnegative Hessians, and the two terms \(v/4\) and \(v/u\) have independent exponent directions, giving positive definite Hessian. Thus \(m(e^s,e^t)\) is strictly convex on \(\mathbb R^2\). It is coercive: bounds on \(v/4\) and \(1/(4v)\) first bound \(v\) above and away from zero, and bounds on \(u/(2v)\) and \(v/(4u^2)\) then do so for \(u\). Every sublevel is compact. It follows that the positive stationary point is unique and the global minimizer.

Stationarity is equivalent to \(A v^2=B+C/w\) and \(A'v^2+B'+C'w=0\). Clearing positive denominators gives
\[
\begin{split}
 &(u^2+4u+1)w^3-\big(2u^3+2u^2+6u+2\big)w
                         -(2u^3+2u^2+2u+2)=0,\\
 &(-2u-1)w^2+(u^3-u-2)w+u^3+u=0.
\end{split}
\]
The two polynomials' Sylvester determinant in \(w\) equals, with the ascending convention of the replay,
\[
 (u^2+1)P_{11}(u),\qquad
 P_{11}(u)=u^{11}+4u^{10}+2u^9-6u^8-12u^7+6u^6-30u^5
         -150u^4-277u^3-210u^2-84u-12 .
\]
This certifies a symbolic algebraic value, not only a numerical optimization. To isolate the real pair, for each fixed \(u>0\) the function \(A(w^2-1)-B-C/w\) is strictly increasing on \(w>1\), starting negative and going to infinity. Exact rational bisection and interval arithmetic check that the remaining stationary expression has opposite signs at \(u=2.09914984918490\) and \(u=2.09914984918493\). Continuity and uniqueness locate \(u_*\) in that interval. Bounding \(w\) there by \(2.0538188208477<w<2.0538188208480\), then using rational square-root brackets, gives the displayed \(y,z,m\) intervals. Replay also verifies \(B(y_*,z_*)/m_*<453/1000\) (where the numerator denotes the largest atom, not the function \(B(u)\) above). Thus the subatom assumption for F298 holds, with the same width exponent \(2\log_2 28\), and the algebraic-field arithmetic version gives deterministic polynomial prefix description.

## 2. A conjugate of the actual minimizer has a strict 2-adic contraction

The polynomial \(P_{11}\) is monic irreducible over \(\mathbb Q\): modulo 103 the exact Frobenius test gives
\[
 X^{103^{11}}\equiv X\pmod{P_{11}},\qquad
 \gcd(P_{11},X^{103}-X)=1 .
\]
Since 11 is prime, all irreducible factors have degree dividing 11 and none has degree one. So \(P_{11}\) is also the minimal polynomial of the positive algebraic \(u_*\).

All conjugate \(u\)'s are 2-adically integral. Their valuations sum to \(v_2(-12)=2\). If a conjugate has positive valuation \(s\), the valuations of the constant through cubic monomials of \(P_{11}\) are \(2,2+s,1+2s,3s\); every higher term has valuation at least \(4s\). If \(s<2/3\), the cubic uniquely minimizes; if \(s>2/3\), the constant uniquely minimizes. Either is impossible at a root. Thus there are three conjugates (with local multiplicity) of valuation \(2/3\), and we may choose one embedding sending the actual minimizing \(u_*\) to such a root. Extend it to the field of the actual \(w_*,v_*\); this is an extension of a **fixed** embedding, not an independent arbitrary choice of radical signs.

In that embedding the quadratic in \(w\) above has unit leading coefficient and linear and constant coefficients of valuation \(2/3\): in each case the \(\pm u\) term uniquely minimizes. Consequently \(w\) is integral and its valuation must equal \(1/3\), by cancellation of the constant and quadratic terms (the linear term has strictly larger valuation once \(w\) is nonunit). Since \(v^2=w^2-1\), \(v_2(v)=0\).

In the notation of F299, the three input norm products are
\[
 c_0=v/u+u/v,\qquad
 c_1=(u+1/u)w/(2v),\qquad
 c_2=(v+1/v)/u=w^2/(vu).
\]
Their local valuations are \(-2/3,-4/3,0\). The corresponding absolute output entries and their signs are those from the **real** positive gauge; once chosen, they are fixed algebraic coefficients in this local embedding:
- the single \(c_0\) column has minimum raw valuation \(-2/3\) and aggregate \(2c_0\) of valuation \(1/3\);
- the four \(c_1\) columns have minimum \(-2\) and aggregate \(4(1+1/u)c_1\) of valuation 0;
- the two \(c_2\) columns have minimum \(-5/3\) and aggregate \(2(1+(u+1/u)/2)c_2\) of valuation \(-2/3\).

The unique minimum in the aggregate forces \(v_2(4m_*)=-2/3\), hence \(v_2(m_*)=-8/3\), while each raw atom has valuation \(\ge-2\). Therefore all normalized atoms have valuation \(\ge2/3>0\). F296 requires only a positive local contraction for the qualitative compactness/finite-span argument: each length-\(L\) normalized word column now has coordinate valuations at least \(2L/3\), still diverging. The explicit Cramer window bound also adapts by taking each new length larger than \(3/2\) times the previous pole bound. Thus bounded width cannot reach the exact mean **at its global minimizer**. The optimization is independent of the width proof's choice of local conjugate; the real weights remain positive and unchanged.

## 3. Replay and scope

`f300-replay/check_optimal_shear.py` builds the integer Sylvester determinant by signed permutations, verifies irreducibility modulo 103, checks the local valuation inequalities, and certifies the real interval and \(B/m<.453\) using exact rational interval arithmetic. The replay's floating interval display is only a human rendering of exact comparisons (the broad certified bound is the one in the theorem). F299 independently verified the input symbolic table. No claim concerns unrestricted physical isotropies, alternatively chosen norms, finite-rank formula search, or observed numerical error. No publication.
