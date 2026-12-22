# F745. Exact Koszul image K-class and a countermodel to a purely Chern-theoretic even-width obstruction

Private continuation and explicit failure mode. No full even-width lower is claimed.

## Exact image class (not merely modulo high support)

For the Grassmannian and the one-term projected Koszul image of F706/F717, let Q have rank q=a+b−1 and let u be the section induced by a fixed nonzero first factor. Its zero locus is regular of codimension q: in a Grassmannian chart, requiring the kernel to contain the fixed line imposes q independent equations (or the locus is empty when there is no such kernel). The wedge Koszul complex of the q coordinates of u is exact below degree q. Thus for the image H_u of Λ^p Q→Λ^(p+1)Q, with p=a−1<q, the actual coherent K-class is

    [H_u] = Σ_(j=0)^p (−1)^(p−j)[Λ^j Q] = λ^p(Q−O)

in K_0(G) with **no** discrepancy in codimension q. At saturation the term image factors are independent and their direct sum injects into the ambient output bundle. Passing to the same proper flat Quot limit as F706 therefore gives the exact class equality [D_0]=[F]−qt λ^p(Q−O). This strengthens the class statement, but on its own does not remove any support-cycle restrictions used for the earlier prime obstructions.

## Specializing to the full 2×2 short core

Here G=P³ of lines in K²⊗K² and D=P¹×P¹ is the smooth rank-one quadric. For t=1 the projected Koszul cokernel is the line bundle L=O_D(3,0) (or O_D(0,3) under the opposite pairing). To see it, on the point l=u_0⊗v_0, the cokernel coordinate is u_0^*⊗((u_1⊗v_0)∧(u_1⊗v_1)), as in the direct matrix check F718. Under the stabilizer this coordinate transforms by L_u^*⊗(U/L_u)^2⊗det V, where L_u is the tautological line in the U factor. The equivariant line bundle is O_D(3,0). Constant corank one on the quadric follows by transitivity, and its cokernel is killed by the reduced quadric equation as in F701; thus it is indeed locally free on D. For general t this cokernel is L^⊕t.

If saturation 3t holds, the limit sheaf D_0 on D is a quotient of L^⊕t. In K_0(P³), using [Q]=4[O]−[O(−1)] and [Λ²Q]=6[O]−4[O(−1)]+[O(−2)], it must satisfy exactly

    [i_*D_0] = 3t[O]−5t[O(−1)]+2t[O(−2)].

Write t=2r. The codimension-one, two and three Chern characters of the right side are respectively r[D], 3r h², −11r h³/3. If c_1(D_0)=(A,B) on D, regular-immersion GRR with normal line O_D(2,2) gives

    rank D_0=r,  A+B=5r,  ch_2(D_0)=0.

In detail, ch_2(i_*D_0)=(A+B−2r)h²; ch_3(i_*D_0)=(ch_2(D_0)−A−B+4r/3)h³. These equations use the exact class, and say nothing about the existence of a compatible border decomposition.

After twisting by O_D(−3,0), the globally generated quotient E of O_D^⊕2r has c_1(E)=(a,b) with a+b=2r and ch_2(E)=−3b. If E is locally free, its kernel's dual in the trivial generation sequence is globally generated and has c_2=b(a−3). Thus b>0 forces a≥3. No assumption of local freeness is needed for the countermodel below.

## Countermodel: all the exact necessary sheaf data are consistent at every even width

For any r choose

    E = O_D(2,0)^⊕r,    D_0 = O_D(5,0)^⊕r.

Each O_D(2,0) is a quotient of O_D² via the basepoint-free pair of squares of coordinate linear forms on the first P¹, valid in every characteristic. Hence D_0 is a genuine quotient of L^⊕2r, with the required rank, first Chern class (5r,0) and second Chern character zero. Its pushed class is exactly the required class above (GRR and torsion-free K_0(P³), or the standard bidegree Hilbert polynomial). So there is no even-width obstruction from merely strengthening the existing calculation to the **full K-class**, even at t=2 where border rank 7 is known.

This countermodel does not produce a saturated tensor degeneration. It shows that the missing ingredient must constrain compatibility with the actual term-wise factorization, impose more than a quotient of the Koszul cokernel, or exploit another flattening simultaneously. In particular do not promote the t=4 case or a positivity-only argument to a global bound.
