# F799. Punctual correction at the exceptional intersection: exact local formula

Private addition to F797; not a new lower bound. Near a bad-pencil point where the exceptional ruling line meets the fixed Borel point \(p_0\in D\), let \(Z\) be any Borel monomial point scheme on D. The finite correction in the sequence
\[
 q_*T(-\Gamma)\longrightarrow q_*(T(-\Gamma)|_{p_D^{-1}Z})\longrightarrow
 R^1q_*(T(-\Gamma)I_Z)\longrightarrow R^1q_*T(-\Gamma)\longrightarrow0
\]
is the cokernel of the first evaluation. In the exact normal model it has a characteristic-free length computed below, where \(d=\deg T(-\Gamma)|_{\text{exceptional fiber}}\), and \(s\) is the coordinate varying along that ruling. The point map \(p_D^{-1}Z\to G\) is finite near this local chart (its fibers have finite support), giving the last surjection. This length model describes the *special* pushforwards, not an assertion about whether two such patches lift to the genuine total Koszul Quot family.

## 1. Coordinates and section modules

Use D coordinates \(a,s\) near the point, representing a rank-one matrix with first row (1,s), second row (a,as). The Grassmannian chart is the graph with second row \((A+B s,C+D s)\) on the projective line of first rows. Introduce \(u=B\), \(v=(D-A)-Bs\). On the incidence Y the relation is \(C+(D-A)s-Bs²=0\), hence the base coordinates become
\[
 (A,x,y,z)=(a-us,\ u,\ us+v,\ -vs).
\]
The remaining point-ideal pullback is exactly \(I_Z(a,s)\). The exceptional surface is u=v=0. Near the exceptional fiber there is the vector-bundle model of F797, with scalar coordinate A, two normal coordinates u,v in the local s-frame, and total space \(O(-1)^2\) normal to P¹. A relative-degree d line bundle can be trivialized as O(d) in this formal model; no formal discrepancy because the normal conormal symmetric powers have nonnegative degree, hence H¹ zero at each order. Tensoring by a local unit does not change the cokernel length.

In the frame around p0, sections of O(d) in homogeneous normal degree n are spanned by \(u^k v^{n-k}s^j\) for \(0\le k\le n\) and \(0\le j\le d+n\), as read from \(\operatorname{Sym}^n(O(1)^2)\otimes O(d)\) on P¹. Their evaluation over the base ring includes multiplication by \(A,x,y,z\); completions by power series do not affect a finite-length quotient.

## 2. Formula and proof

Let \(\mathcal S_Z=\{(i,j):a^i s^j\notin I_Z\}\). The evaluated image consists exactly of the span of surviving monomials \(a^i s^j u^k v^\ell\) satisfying \(j\le d+k+\ell\). Containment: the section generators satisfy this inequality, which each monomial of A,x,y,z preserves. Reverse: at i=0 all such monomials are already generators. To introduce \(a^i\), multiply the preceding monomial by \(A=a-us\); the additional term \(a^{i-1}s^{j+1}u^{k+1}v^\ell\) also satisfies the inequality and has smaller a-exponent, so subtract it by induction (or it is zero modulo the monomial ideal). This argument is purely coefficientwise with unit coefficients.

The missing monomials at fixed (i,j) in normal degree n are all \(n+1\) if \(0\le n<j-d\), and none otherwise. Hence length
\[
 \operatorname{len}\operatorname{coker}(\mathrm{ev})=
    \sum_{(i,j)\in\mathcal S_Z} \binom{\max(0,j-d)+1}{2}.
\]
For \(Z\) length4 concentrated in the varying s-direction, j=0,1,2,3. Then lengths are 100,34,20,1 at d=−5,−2,−1,2, respectively. If it is curvilinear entirely transverse to the varying ruling, j=0 four times, lengths are 60,12,4,0. A (2,2) four-box scheme gives 72,18,8,0. These corrections are in addition to the generic exceptional-curve sheaf lengths in F797, not a basis change of those lengths.

The linked F799_EXCEPTIONAL_PUNCTUAL_EVALUATION_LENGTHS.py separately builds graded base-module powers using coordinates A,x,y,z and exact Gaussian elimination at 2,3,101 for all partitions through length4. Its results in F799-EXCEPTIONAL-PUNCTUAL-EVALUATION-LENGTHS.json agree with the formula. Neither a mismatch of left/right exceptional point lengths nor a claimed pairing of identical relative twists follows from this calculation.
