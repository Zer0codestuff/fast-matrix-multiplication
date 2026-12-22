# D809 — A 343-product deformation beats every three-level rank-seven recursion on every Schatten power proxy

Let δ be the balanced ordinary real rank-seven Strassen formula in trace orientation, with special term I⊗I⊗I and six rank-one terms, and write
`Φ_(p,κ) = Σ_atoms (||A||_{S_p} ||B||_{S_p} ||C||_{S_p})^κ`, (1≤p≤∞, κ>0).
There is an **exact analytic 343-product arc** for ordinary 8×8 multiplication through δ^{⊗3} that strictly decreases **every** one of these objectives for all sufficiently small nonzero parameters. It is not in the entire physical gauge orbit optimized in D794. It also beats every ordinary three-level rank-seven expansion (even if each child picks a different exact seven-term formula, before any cross-leaf recompressions). Tensor replication extends the strict separations to every L≥3; it does not lower ordinary multiplication rank, the scalar arithmetic exponent, or assert actual reduced floating-point error.

In the Frobenius squared proxy at the simple point t=1/3, the precise equilateral-metric values are
`8,000,000/729 = 10,973.9368998628… → 683550348800/62462907 = 10,943.3002982074…`.
The counts are 343 nonzero factors, 28 strictly improved atoms, and 315 unchanged contributions. For **ordinary unweighted Frobenius with actual rational factors**, another pinned tape by one rational global conjugation has Φ≈10,943.2864690562, strictly below the same optimum of the real recursive baseline. The equilateral-metric replay uses rational coordinates but physical balancing is by (P=(1,\tfrac12;0,\tfrac{\sqrt3}{2})); this distinction matters. In particular the equilateral witness gives an algebraic physical formula and the ordinary rational witness gives a rational physical formula.

## 1. Exact identity by fusing two controlled physical gauges

In the integer cyclic trace coordinates for standard Strassen, take (S=P^TP=(1,\tfrac12;\tfrac12,1)), (X=(0,1;1,0)), and (Z=(-1,-2;2,1)). Adjoint (\dagger) is with respect to S; (X^\dagger=X, X²=I, Z^\dagger=-Z, Z²=-3I). Tensor coordinates inherit (S^{⊗3}). Zero-based terms 1 and 4 (M2, M5 in the scalar convention) have (A_iX=A_i) and on those i the rank-one B has (\langle X B_i,B_i\rangle_S=\tfrac12|B_i|_S²). Here (\langle M,N\rangle_S=tr(M^\dagger N)) on these real matrices. Call this two-element label set J.

Let the parameter t be real and set (c=(1-3t²/4)/(1+3t²/4)), (s=t/(1+3t²/4)), (a=3s²), so c²+a=1. Use operators on the single shared physical A/B index:
`U=I⊗X⊗Z,\quad V=X⊗I⊗Z,\quad W=I⊗I⊗Z,\quad G=cI+sU,\quad H=cI-sV,\quad R=cI+sW.`
They are individually S^{⊗3}-orthogonal and commute with R. For a label triple (i,j,k), the first conditional formula acts by ((A,B,C)→(AG^{-1},GB,C)) when i∈J; the second similarly uses H when j∈J. Each alone preserves the full tensor: on each selected fixed label, it is a physical isotropy on the remaining complete two-digit ordinary multiplication. Outside the union of the two conditions keep the original atom, and on exactly one condition keep its corresponding changed atom.

At the intersection i,j∈J, fix i,j and sum over all k. There (AG^{-1}=AR^{-1}) and (AH^{-1}=AR), by A_i X=A_i and A_j X=A_j. The original slice is an ordinary third-digit multiplication tensor times fixed factors on the first two digits. It is invariant under the third-digit physical R on the A/B edge. The two transported slice tensors remain invariant under it because their respective G,H commute with R. Therefore their slice sums can be represented with original A and C and respective new B equal to (R^{-1}GB) and (RHB). The sum of both transported slice tensors minus the original tensor uses just one product for each k, with
\[
B'= (R^{-1}G+RH-I)B =
 \big[I+a(X_1+X_2-2I)+cs(U-V)\big]B,
\]
where (X_1=X⊗I⊗I, X_2=I⊗X⊗I). This is an exact **inclusion–exclusion of whole slices**, not a claim that the two summands can be combined termwise before the compensating coordinate change. The new whole formula is the sum of the two exact conditional formulas minus the original; hence it is exact at every rational t, and all 343 terms remain active near t=0.

## 2. Simultaneous all-Schatten decrease

On an intersection B factors on the first two digits are rank one, with left-column product (u=b_i⊗b_j); put (v_1=Xb_i⊗b_j, v_2=b_i⊗Xb_j), in the (S⊗S) inner product. Then all three squared norms equal N=||u||², (\langle u,v_l\rangle=N/2), and (\langle v_1,v_2\rangle=N/4). The left action on the third digit is an embedded map with row factor unchanged, of the form
\[
u'⊗I+cs(v_2-v_1)⊗Z,\qquad
u'=u+a(v_1+v_2-2u).
\]
Its adjoint Gram is scalar: the cross terms cancel using (Z^\dagger=-Z) and the real symmetry of the first-digit inner product. Further, (|u'|²/N=1-2a+(5/2)a²), and (|v_2-v_1|²/N=3/2). Thus
\[
(B')^\dagger B'=\rho\, B^\dagger B,\qquad
\rho=1-2a+\tfrac52 a²+\tfrac92 c²s²=1-\tfrac a2+a².
\]
Every singular value of B scales by (\sqrt\rho); A and C are unchanged. For (0<a<1/2) all 28 contributions strictly decrease for all p,κ. The other 315 atoms are unchanged or related to their originals by isometries, so all their contributions stay unchanged. These identities hold even at the special full-rank third-digit term. At t=1/3, c=11/13, s=4/13, a=48/169, and (\rho=1-(48/169)/2+(48/169)^2). Minimizing within this one-parameter family gives a=1/4, (\rho=15/16). For p=2,κ=2, subtract ((1-\rho)\,4(64/27)^2(200/9)) from the balanced 343-product value. In particular the balanced Strassen cube is stationary (D795) but is not a local minimum in the full exact 343-product variety.

## 3. Correct baseline and prior

The seven-product exact Strassen optimum on one ordinary real digit, for this additive Schatten-power objective, is (f_{p,κ}=2^{3κ/p}+6(8/(3\sqrt3))^κ) (de Groote’s classification and D786/D794; the Frobenius Γ/Φ base values are already in [Xie et al., §3.2 and Appendix C](https://arxiv.org/html/2609.26077v1#S3.SS2)). For an arbitrary recursive depth-L seven-product tree, each leaf coefficient weight is a product of base weights along its path, by Schatten multiplicativity. Apply the lower bound (f_{p,κ}) at every node and induct; the total raw-leaf weight is at least (f_{p,κ}^L), without assuming branchwise gauges or any stationarity. The stronger different D794 control includes every physical sandwich of the fixed balanced tensor power, even big gauges mixing all three levels. D809 beats both controls, without disputing either theorem. Neither control includes arbitrary global gauges of recursively heterogeneous trees followed by joint refactorings; no lower bound for that larger comparison is claimed.

The public Xie bound explicitly restricts the larger-format statement to genuine product-gauge recursive families, so D809 is **not a contradiction of Xie**. Initial primary literature search on 343 products, Frobenius stability, and the 8×8 Strassen cube identified Xie's exact base comparison and the established stability/switching literature, not this exact all-Schatten descent; only this scoped comparison is claimed. This is different from D787–D793's entrywise worst-output proxy and different from runtime. For L≥3 tensor with balanced Strassen^(L−3) to get strict defeat; using repeated improved cubes yields a genuine smaller exponential base for these proxies than all raw rank-seven recursive trees, with no change in count 7^L.

## 4. Replay and falsification guards

- Working rational pullback archive: `8x8x8_m343_Q_D809-exact-Frobenius-descent-factors.json.gz`, raw SHA `15e46a77909e1ef68817399ec1972e8a8716f8ee81185fe1742920749776da4a`. `verify_D809_rank343_nonphysical_exact_Frobenius_descent.py` reconstructs coefficients, checks 28 entire exact weighted Gram identities, and checks all 262,144 Brent equations by an independent direct dense integer contraction with proved absolute accumulation bound <870,000. At t=1/3 the per-mode denominator bounds are 13,169,1.
- Physical rational archive: `8x8x8_m343_Q_D809-plain-Frobenius-factors.json.gz`, raw SHA `acbc3d942928cacf9a4794d2192029238e462a38a38ed08b355e7b60584b49fd`. Exact cyclic conjugation by (\begin{pmatrix}1&1/2\0&13/15\end{pmatrix}^{⊗3}) and exact unweighted norm comparisons are checked by `verify_D809_ordinary_rational_Frobenius_control.py`. This is not a floating approximation to any value substituted into an exactness test.
- D808 exact pre-replay is `verify_D808_negative_second_order_compatible_tangent.py` (one-by-one label sets, exact coefficient −409600/2187 and a full 198,945-entry zero second-jet quotient); not needed for D809’s direct exactness or norm proof. The all-tangent floating inertia scout is not a certificate and is not used in any theorem here.
