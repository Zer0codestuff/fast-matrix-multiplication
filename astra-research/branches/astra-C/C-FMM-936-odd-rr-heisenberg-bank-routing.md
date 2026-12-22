# C936 — Group-algebra form of the odd RR bank; cancellation-free routing obstruction

**Scope.** The odd-label affine geometry with symmetric intercept and the C892 signed degree-one private tape admit an exact reindexing into Heisenberg translations. The bottleneck in full arithmetic is not removed. There is a model-specific lower bound on cancellation-free addition of the literal bank values, valid even when different projected types share bank products. This is not a lower bound for signed linear routing, transforms with cancellation, nonliteral banks, or masked multiplication itself.

## 1. Literal group parametrization

Let \(K\) be the odd-characteristic **label** field. Write a physical on-mask output as \(g=(a,x,c)\) using \(c=b+ax/2\), so its line has intercept \(b=c-ax/2\). Use
\[
 (a,x,c)(a',x',c')=(a+a',x+x',c+c'+(ax'-xa')/2).
\]
The projected type \(\tau=\pi(x)-\pi(a)\) is a group homomorphism to a finite additive group. For chosen \(s_\tau,r_\tau\ne0\), the maps \(h_\tau(v)=(s_\tau v,r_\tau v,0)\), \(v\in V\), form a subgroup of its kernel; the symplectic central term vanishes on one slope-abscissa direction. The RR batches with the symmetric offset are exactly \(g h_\tau(V)\), i.e. the fibers' left cosets of this subgroup. Indeed, relative to \(g\) with line intercept b the line at parameter v has
\[
 a_v=a+s_\tau v,\qquad
 b_v=b-s_\tau x v-(s_\tau r_\tau)v^2/2,
\]
and its point is \(x_v=x+r_\tau v,\ y_v=b_v+a_vx_v\).

For an ordered crossing from parameter \(u\) on the row side to \(u+\lambda\) on the column side let \(v=u+\lambda\). A physical bank pair is recorded by the triple \(g'=(a_u,x_v,b_u+a_ux_v/2)\) and a separate offset \(\delta=y_v-b_u-a_ux_v\). Expanding gives the **literal** index
\[
 g'=g h_\tau(u)(0,r_\tau\lambda,0),\qquad
 \delta=s_\tau r_\tau\lambda^2/2,\qquad \tau'=\tau+\pi(r_\tau\lambda).
\]
This needs no assertion that changing tableau representatives leaves the intercept fixed. The group operation gives exactly the central adjustment. It acts only on labels, with no division by 2 on the data side.

Choose any additive identification \(V\cong\mathbb F_m^2\), \(m=\sqrt{|V|}\), and use C892's affine-function lane labels \(c_\ell(u)\) for \(\ell<w\). The equal-label tests and coefficients are invariant under additive translation of the enumeration, because all \(c_\ell\) are additive. Private coefficients for output g at relative u are:
- A-last: \({\bf1}_{u=0}\); B-last: \(-{\bf1}_{u=0}\).
- Any earlier lane \(\ell\): \({\bf1}_{u\ne0,c_\ell(u)=0}\) on both sides.
Shared coefficients come only in equal earlier lanes and use \(c_\ell(u)=c_\ell(v)=0\), allowing u=0 or v=0.

For \(\lambda\ne0\), subtracting private from shared to get the uncancelled error, and changing sign to apply the correction, gives signed kernel coefficients \(\epsilon_{\ell,\ell'}(u,u+\lambda)\). If \(\ell,\ell'<w\) are distinct, the two distinct affine evaluation maps give a unique u satisfying \(c_\ell(u)=0,c_{\ell'}(u+\lambda)=0\), which may be omitted by pole tests. If the lanes are equal earlier lanes, all cases with nonzero u and v cancel and only u=0 or v=0 are possible. With a last lane, its parameter is forced zero. For each \(\lambda\) there are therefore \(O(w^2)\) translations, not \(k\) independent coefficients per lane pair, where \(k=|V|\).

Writing \(P_{\tau',\delta,\ell,\ell'}(g')\) for the corresponding literal bank monomial, the entire error correction is exactly
\[
 \sum_{\lambda\ne0}\ \sum_{\ell,\ell',u}
 \epsilon_{\ell,\ell'}(u,u+\lambda)\,
 P_{\tau+\pi(r_\tau\lambda),\,s_\tau r_\tau\lambda^2/2,\,\ell,\ell'}
       \big(g h_\tau(u)(0,r_\tau\lambda,0)\big).
\]
Both phases of the original shared/private decoder are included here; this is a direct output correction, not a gate-level correction for another private tape. Upon choosing representatives of the type fibers, it is a matrix of group-algebra shift operators on the common kernel of the type. This provides a natural Fourier entry point but a naive transform leaves a nonabelian routing problem, and no near-linear update is claimed.

## 2. Even a single lane pair forces superlinear cancellation-free addition

Fix an earlier lane \(\ell\), and set every formal bank variable other than the ordered pair \((w,\ell)\) to zero. Since \(w\) is the A-last lane, u=0. There are exactly \(m-1\) nonzero \(\lambda\in\ker c_\ell\), and every corresponding correction coefficient is +1 after sign normalization by the displayed decoder. Distinct \(\lambda\)'s give distinct bank columns as \(r_\tau\ne0\). The physical A input row is always the **target** line \((a,b)\); there is therefore no common formal bank variable between target rows on different physical lines.

For two distinct target points on the same line, write their abscissae x and x', and type-dependent labels \((s,r)\) and \((s',r')\). A common bank point means
\[
 x+r\lambda=x'+r'\lambda',
 \qquad sr\lambda^2=s'r'\lambda'^2.
\]
If \(sr/(s'r')\) is nonsquare, none are shared. Otherwise \(\lambda'=\pm d\lambda\) for a fixed nonzero square root d. For either sign, \((r\mp r'd)\lambda=x'-x\) has at most one solution, since x' differs from x. Hence the \((w,\ell)\) cancellation supports at any two different outputs share at most **two** bank variables. No assumption on dependence of type selectors, inverse fibers, or the choice of palette is needed.

Now regard paid bank values as independent formal inputs to the linear routing. In any cancellation-free binary addition circuit over nonnegative integers for these correction sums, every useful gate with support ≥3 can feed at most one output. Each output sums \(m-1\) different inputs with coefficient 1. Its nonnegative dependency cone is a tree when expanded toward occurrences of the bank variables (sharing within this output would cause coefficient ≥2), so cutting that tree at supports of size at most 2 shows that at least \(\lceil(m-1)/2\rceil-1\) gates with support ≥3 are needed for this output. Thus the selected single species already needs
\[
          E\,\max(0,\lceil(m-1)/2\rceil-1)
\]
additions, where \(E=Q^3\). A cancellation-free routing for all bank species would restrict to the same circuit on setting unused inputs to zero and cannot do better. The bound also applies to a model allowing uniform bank/output sign rescalings but no cancellation along useful paths. The original signed circuit may use cancellation; this proves no general addition lower bound. If \(m\) grows as a power of Q in the polynomial-width tape, direct monotone aggregation alone cannot give \(O(E\operatorname{polylog}Q)\) arithmetic.

## 3. A small literal bank cannot use a globally commuting steering family

For the same one lane species, let D be the number of different ratios \(\rho_\tau=r_\tau/s_\tau\) among the projected types. A bank species is the pair of labels \((\tau',\delta)\). Given also \(\rho_\tau\), the nonzero \(x\)-shift \(\xi=r_\tau\lambda\) obeys \(\xi^2=2\rho_\tau\delta\), hence has at most two values. Then \(\tau=\tau'-\pi(\xi)\) and \(\lambda=\xi/r_\tau\) are determined. Each species therefore comes from at most \(2D\) of the \(|M|(m-1)\) choices of original type and relative lane word (\(M\) denotes the projected type group). For any one such choice, the right-translation formula is a bijection on its fiber, so **every** one of the \(E/|M|\) literal bank positions in that species is used. It follows that even this one literal species family requires at least \(E(m-1)/(2D)\) products, and an \(o(E)\) bank demands \(D/m\to\infty\).

Two steering subgroups of different ratios do not commute in the full Heisenberg group: a nonzero v in each yields central commutator \((s_\tau r_{\tau'}-s_{\tau'}r_\tau)vv'\ne0\). Thus a globally commuting subgroup choice (D=1) cannot make the bank small in this chart, independent of how the cosets or private label code are generated. This does not preclude a character-specific diagonalization, a different tape, or a decomposition of noncommuting kernels.

## Reproduction

The companion fixture uses two odd nonprime label fields and checks the physical intercept, point ordinate, group shift and exact bank coefficient signs independently. It also checks all same-line intersections for each sampled lane and a nonbasepoint ordering of matching labels. This verifies small instances only; the coefficient/intersection arguments are symbolic above.

