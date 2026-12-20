# Full classification of an integral three-slot complementary selector

Consider a fixed integral chart with two independent old rows in each input mode and three native slots, with split old factor matrices. The complementary-kernel identity from [the previous round](../shared-refunds/LINEAR-FLAGS.md) says that the block paid rank is \(s+\operatorname{rank}(aX+bY+cZ)\), where the \(X,Y,Z\) are independent invertible \(s\)-by-\(s\) matrices over \(R=\mathbb Z((t))\). The coefficients are the componentwise products of two kernel vectors. This note gives the complete minimum for every constant coefficient triple, including genuinely nonconstant Laurent and noncommuting selectors.

## Normalize the triple

Discard a common nonzero integer factor for rank questions (not for Smith factors or splitness) and absorb signs into \(X,Y,Z\). If none of the remaining coefficients is 1 and some prime divides two but not the third, reduction modulo that prime makes the residual invertible. This proof in fact applies whether the other surviving coefficient is 1 or not. Thus the residual then has full rank \(s\) at every size. In a content-one all-nonzero triple the alternative is pairwise coprimality. With only one nonzero coefficient the residual always has rank \(s\). With two, the residual can be zero exactly when their normalized magnitudes both equal 1; otherwise a prime dividing the one which is not a unit gives full rank.

If two or more normalized coefficients equal 1, every size has residual zero over \(R\), by repeating the scalar solution \(X=1,Y=-1-ct,Z=t\) in the two unit-coefficient slots and the remaining slot. In the interesting case, all magnitudes are positive and pairwise coprime, and at most one is 1. If one is 1, call it \(a\); thus \(b,c\ge2\).

## A complete test for sizes \(s\ge2\)

Normalize \(X=I\) by multiplying on the right by \(X^{-1}\). Set \(a+bu+cv=0\) with \(u,v\in\mathbb Z\), so any solution has \(Y=uI+cW,\ Z=vI-bW\). We have \(\gcd(u,c)=\gcd(v,b)=1\). Vanishing residual is possible exactly when there are \(\sigma,\tau\in\{1,-1\}\) with
\[
 \sigma\equiv u^s\pmod c,\qquad
 \tau\equiv v^s\pmod b,\qquad
 \tau\equiv (-b/c)^s\sigma\pmod a .
\]
The third congruence is void for \(a=1\). Necessity over \(R\) is not merely constant-coefficient necessity: reducing the determinant of \(Y\) modulo \(c\) and that of \(Z\) modulo \(b\) forces their Laurent valuations to be zero, since the nonzero constant residues \(u^s,v^s\) persist. Their leading signs then satisfy the remaining congruence by reducing modulo \(a\). This covers arbitrary Laurent phases.

For sufficiency we construct constant commuting matrices. A monic integral companion \(W\) has homogeneous determinant \(\det(xI+yW)=x^s+yG(x,y)\) with any chosen integral homogeneous \(G\) of degree \(s-1\). It must satisfy
\[
 G(u,c)=(\sigma-u^s)/c,\qquad G(v,-b)=(v^s-\tau)/b .
\]
The two primitive points \(P=(u,c),Q=(v,-b)\) have determinant \(a\). A unimodular change of homogeneous coordinates sends them to \((1,0),(r,a)\), with \(\gcd(r,a)=1\). The integer evaluation lattice of homogeneous degree \(n=s-1\ge1\) at these two points is exactly \(\{(x,y):y\equiv r^n x\bmod a\}\). The first coordinate is free and the remaining monomials at the second point have gcd \(a\): take \(r^{n-1}a\) and \(a^n\). Since \(Q\equiv rP\bmod a\), the lattice congruence for the two prescribed values is exactly \(\tau\equiv r^s\sigma\bmod a\), i.e. the third condition. The companion construction uses the same standard determinant idea as matrix exceptional units (e.g. [Exceptional and complementable units in rings, Proposition 3.1](https://link.springer.com/article/10.1007/s40065-026-00646-z)); the result here is the complete small-chart criterion rather than the companion-matrix method itself.

## Exact rank one when the test fails

At any \(s\ge2\), choose the first \(s-1\) columns of \(Y=uI+cS,\ Z=vI-bS\), with \(S\) the shift down by one coordinate. These columns cancel in \(aI+bY+cZ\). Each bank has a primitive cofactor row on its last column, since the two extreme cofactors are coprime. Complete each with an integer last column of determinant one. Only the last residual column can be nonzero. It can be made primitive over \(R\): add \(B_0t^{-1}\) times the first column to the last column of \(Y\), and \(C_0t^{-1}\) times the first column to the last column of \(Z\). Choose \(B_0=C_0+1\) and \(bu-aC_0\equiv1\bmod bc\), which is solvable by \(\gcd(a,bc)=1\). The two leading residual coordinates are then \(bu-aC_0\) and \(bc\), a primitive pair. The two determinants do not change. If the floor criterion fails the minimum paid rank is exactly \(s+1\) with a split paid map for the primitive original relation. Multiplying the relation back by a nonunit common content preserves rank but can destroy splitness.

At \(s=1\), in the pairwise-coprime case with at most one coefficient 1, the three coefficients are distinct. A lowest Laurent degree can cancel only if all three enter with signs summing to zero, since no two magnitudes coincide. This ordinary signed relation is sufficient too. Otherwise the scalar residual minimum is one; splitness of that rank-one residual is not generally asserted.

## All old output weights can be signs

If \(c=a+b\pm1\), find integers \(u_0,v_0\) with \(a u_0+b v_0=1\), take
\[
 A=\begin{pmatrix}b&-a&0\\-c u_0&-c v_0&1\end{pmatrix},\qquad B_0=(I_2\mid-\mathbf1),
\]
and use old output coefficients \((1,1,-1)\). The target matrix \(P=A\operatorname{diag}(1,1,-1)B_0^\mathsf T\) has determinant \(a+b-c=\pm1\); gauge \(B_0\) by \(P^{-\mathsf T}\) to get the exact ordinary dot. Its complementary coefficients are \((a,b,c)\) up to a common sign.

Take \(a=3,b=5^e,c=5^e+2\) for odd \(e\), so the coefficients are pairwise coprime. The reduction modulo \(5^e\) requires \( ( -3/2)^s \equiv \pm1\). The ratio is \(1-5/2\), hence can only approach \(+1\bmod5\); the binomial theorem gives valuation \(1+v_5(s)\) for its difference from one. Thus every admitted size is divisible by \(5^{e-1}\), already exponential in the displayed chart's coefficient size. Admission at some finite size follows from the three congruences (take a sufficiently divisible common exponent so all signs are \(+1\)). Every prime localization has a scalar Laurent solution: pick two coefficients that are units there, use their signed leading cancellation, and assign degree one to the remaining variable. This witness has all three local leading coefficients units. The signed-output version does not assert that \(5^{e-1}\) is the entire period, since the remaining two congruences can impose more.

Run python3 -B three_forms.py and python3 -B verify_three.py. The replay derives the norm compatibility separately by lattice indices, not by using the constructor's interpolation. The initial bank contains 7,560 linked sign tests, 390 exact determinants, 270 split-rank-one residual replays, and 28 exact signed-output ordinary base coefficients. No square rank or unrestricted exponent is claimed.
