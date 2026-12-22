# F717. Arithmetic lower bounds survive arbitrary disjoint scalar attachments

Private candidate, no general border-rank additivity claim. This extends F688's scalar-minor trick to the complete rectangular Chow/K obstructions.

Fix a,b≥2 and their A=K^a⊗K^b, with q=a+b−1, p=a−1, δ=binom(q−1,p). To M=<a,b,t> append m scalar blocks sharing A but each with its own new input/output coordinate:
```
 T=M + Σ_(j=1)^m alpha_j ⊗ b_j ⊗ c_j,
```
where alpha_j is any nonzero vector in A, and the b_j and c_j are separate basis directions outside both original variable spaces. No independence of the alpha_j is assumed. The geometric border rank of T is at least qt+m. If any of the valid saturation obstructions of F701/F706/F708–F713 excludes qt for the full M, then T has border rank **at least qt+m+1** in that same regime. Unlike simply restricting T back to M, the extra m is retained. Theorem is a lower at the indicated leading threshold, not Rbar(T)=Rbar(M)+m in general.

## 1. Saturated decompositions imply the same supported quotient as for M

On G and with the projected Koszul map of F701, the map for T is the direct sum of K_M and m single Koszul wedge maps
  Λ^p Q -> Λ^(p+1) Q,  z -> u_j ∧ z,
with u_j the image of alpha_j. At a generic G-point the rank is (qt+m)δ: active rank qtδ by F701, scalar block rank δ each. Thus the usual rank bound gives ≥qt+m. If T has that border rank, take the fixed-target Quot specialization as in F706: generically the image of the sum of qt+m rank-one arrows is the direct sum of their rank-δ image subsheaves, and the ambient target F' is fixed. Their quotient D'_0 limits flatly, is a quotient of coker K_T, has generic rank equal to rank(F')−(qt+m)δ, and satisfies
  [D'_0]=[F']−(qt+m)[Λ^p(Q−O)] modulo support codim q.
No assertion about a limit of individual first factors is needed.

For each scalar wedge block, its cokernel S_j is torsion-free. Indeed u_j is a regular section of Q, with vanishing locus the smooth codim-q sub-Grassmannian of quotients killing alpha_j. The wedge Koszul sequence for u_j is exact except at its top cohomological position; p+1<q because b≥2. Thus S_j identifies with the image of the next wedge map, which is a subsheaf of a bundle. Its K-class is
  [S_j]=[Λ^(p+1)Q]−[Λ^p(Q−O)] modulo support codim q,
because away from the zero locus the image of the first wedge is Λ^p(Q/Ou_j). The regularity assertion can also be checked in a local Grassmannian chart: a kernel containing the fixed line imposes q independent linear coordinate equations.

Now coker K_T splits as S⊕A_D, with S=⊕S_j torsion-free and A_D=coker K_M supported on the reduced Chow divisor D (blockwise adjugate). The torsion-free quotient D'_0 / torsion has rank equal to rk S. The map S onto this torsion-free quotient is surjective because A_D maps to zero there, and an equal-rank surjection between torsion-free sheaves is an isomorphism (kernel is a rank-zero subsheaf of a torsion-free sheaf). Its inverse followed by the map S→D'_0 gives a splitting, so D'_0≅S⊕D_0 with D_0 a quotient of A_D. Subtracting classes gives the **same** low-codimension K-class as for an assumed saturated decomposition of M alone:
  [D_0] = [F]−qt[Λ^p(Q−O)] modulo support codim q.
In particular D_0 is a genuine sheaf on the reduced Chow divisor, exactly the input to F706/F708/F710. F701's divisibility can alternatively be read directly from the first class ch1(D_0)=tδ(b−1)/(q−1)·h: the generic multiplicity of an actual sheaf on D is integral and [D]=δh. All stated obstructions therefore apply, proving the extra +1.

## 2. Scope and examples

- At a=b=2, odd t and any m, this reproves the scalar attachment F688 (makes no even-t claim).
- The same argument works for any appended S in the two disjoint legs sharing A whose generic projected Koszul map attains rank r_S·δ on an exact rank-r_S formula and whose cokernel is torsion-free. Then the generic rank and class cancellation replace m with r_S. This is a sufficient criterion, not a claim that arbitrary masked spectators satisfy it.
- E.g. under the F708 d4 prime obstruction, <8,8,3458> with any m independent scalar-output copies of arbitrary linear forms in the common 8×8 input still requires ≥51,871+m, not merely ≥51,871. The full existing numerical comparison and characteristic scope remain those of F708 and the parent theorem.
- Keep proof local. In particular do not conflate q t + m rule with a strong border direct-sum theorem or with ordinary tensor rank.
