# F883. The uniform residue quartic is a simple component of the actual paired divisorial torsion

Private conditional bridge between F877 and the original Quot geometry. Assume the full width-eight saturated arc has (P=2m) and its 24 short residue heads are nine-wise independent in the (O(2,2)) embedding. Let (C\subset D\) be the smooth rational ((1,3)) or ((3,1)) curve forced by F877. Then **C itself occurs in the common paired divisorial torsion Γ of F747, with multiplicity exactly one**. Moreover at least six of the 24 distinct residue centers have both local Quot profiles, after normalization and local basis changes, of the form
[
           E_L\simeq O_D^4\oplus O_C,\qquad
           E_R\simeq O_D^4\oplus O_C
]
at the given point (line bundle factors are immaterial over the local ring). This uses the genuine global paired Quot, not the abstract local opposite graph models. It is not a width-eight exclusion.

## 1. Purely local criterion for a residue center to be present

Use the paired Quot of F747 on (X=P^3_R), **of the original chosen arc**, without changing its distinct residue heads by a torus limit. Let (S_L,S_R\subset O_D^8) be the normalized kernels of its special quotients. Their reflexive hulls on the smooth surface are bundles of rank four. Their inclusions extend (S_D^{**}\to O_D^8) by Hartogs (subscript (D=L,R) here means the orientation, not a dual). They have determinant-Plücker sections in copies of the pair's common determinant line (O_D(a,b)), where (a+b=8), (a,b\ge 3). The common effective divisorial torsion Γ is the divisorial common zero of these minors, as seen over each divisor's DVR. Set (\tau_D=\operatorname{len}(S_D^{**}/S_D)), so F747 gives
[
         \tau_L\le b(a-3),\qquad \tau_R\le a(b-3).
]

At a point where (S_D=S_D^{**}) and some Plücker minor is a unit, the special quotient (E_D\) is free over (O_{D,p}). The original special term-image sheaf (H_{D,0}\) on (P^3) is then locally free at p: its cokernel in the ambient bundle is killed by the regular Cartier normal equation and is free over the surface, hence has projective dimension at most one over (O_{P^3,p}). The whole family (H_D\) is (R)-flat (torsion-free over a DVR), so freeness of its reduction implies freeness at p in the total space, by lifting a basis, Tor exactness and Nakayama. Its generic fiber is the direct sum of the (Q/O a_i) term sheaves (possibly with the paired twist); each one is singular at its actual projective short center because its defining vector has three local parameter coordinates there. The freeness open therefore cannot contain the specialization of any of these singularities. Conclusion: on EACH side, every residue center either lies in the support of (S_D^{**}/S_D) or all the determinant minors vanish there.

## 2. Compare the number of distinct centers with the intersection degree

If Γ does not contain C, one minor restricts to a nonzero section of (O_C(a,b)), degree (d_C=(a,b)\cdot C\). There are at most `d_C+τ_D` distinct residue centers on C by the local criterion, counting possible intersections with all other curves automatically in the section's degree. For ((a,b)=(4,4)), (d_C=16\) and each (\tau_D\le4\), yielding at most 20. For ((3,5)) or ((5,3)), (d_C\le18\) and one side has (\tau_D=0\), yielding at most 18. Both contradict the 24 distinct residue heads (distinctness follows already from nine-wise independence). Thus Γ contains C. Since C has a bidegree coordinate three and the corresponding coordinate of Γ is at most five, this component has multiplicity exactly one.

## 3. One common minor counts the bad points in both orientations

On the function field of the surface, the two normalized saturated kernels are mutual annihilators (F747, by pairing the codimension-one lattice maps in the reduced ambient normal). Their decomposable Plücker tensors are therefore related by the usual coordinate complement and determinant identification. They are sections in the SAME line bundle (O_D(a,b)) after fixed choices of determinant line isomorphism. The rational ratio between the complementary lists of sections has divisor zero: both common divisorial zero loci are exactly Γ. On the smooth projective integral surface this ratio is a nonzero constant. Thus the complement list of minors agrees globally up to one constant, not just at the generic point.

Divide these complementary lists by one local defining section of C, globally interpreted as the sections of (O_D(a,b)(-C)). Some common complementary minor remains nonzero on C, because C occurs in Γ with multiplicity one. On C its degree is (d_C-C^2=d_C-6). Outside its at most (d_C-6) zeros both determinant minors vanish simply along C, and no other torsion divisor passes there. Outside the additional supports of the two punctual defects (at most (\tau_L+\tau_R) distinct points), both kernels are locally free and their normalized inclusions have rank drop exactly one there: if rank dropped by two, all maximal minors would have order at least two in the local maximal ideal by a unit-pivot elimination, contrary to a minor equal to the smooth C parameter times a unit. Eliminate a unit rank-three block in each inclusion; all remaining coordinates are divisible by the C equation, and a remaining entry is that equation times a unit. Local row operations give the single diagonal C parameter plus three unit coordinates, proving the displayed profile in both orientations.

Finally `24-(d_C-6)-τ_L-τ_R` is ≥6 in all three possible bidegrees: at (4,4) use (16,4,4), and at (3,5)/(5,3) use (18,0,6) in the appropriate orientation. This count requires no assumptions about incidence or positions of the other points.

## Scope / what is now missing

F882 placed the centers to error order on a DVR graph of this rational quartic. F883 says it is also a **reduced component** of the actual vertical torsion with several uncomplicated actual center limits. A local analysis at such points can use a simple old (C) parameter rather than the nonuniform thick (x^4 y^4) graphs. It does NOT identify the pointwise normal lifts of the generic centers with a single lower-degree normal section, nor establish a flat ambient curve of all centers. Both must still be justified before applying the obstruction to one-more-order hulls in F882 or the quadric lifting idea. Collision-heavy arcs and larger poles remain outside this result.
