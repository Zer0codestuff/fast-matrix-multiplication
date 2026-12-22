# F838. Same-direction chain pairs and a new input-head constraint

Private, not independently audited yet. For a common A ruler (a,b), take two positive-length singular chains on independent long supports, BOTH oriented k or l inputs to k+1 or l+1 outputs:

    T = M_n + K_k(a,b) + K_l(a,b),    k,l >= 1.

Its geometric border rank is strictly greater than 3n+k+l+1 if n is **even** (all widths) or n is odd and n<=5, in every characteristic. For a single chain K_k with k>=3 appended to those same native widths, each primitive B-factor of every theoretically saturated (3n+k+1)-term arc has this restriction: if its chain component has valuation d<m (m = approximation error order), its leading chain direction must lie on the rational normal evaluation curve in P(B_chain). In contrast F837 confines all C heads to native output (for its separate set of n), independent of the new B direction claim. There is NO global full-width-eight lower here.

## 1. Parity is reversed compared to opposite-oriented chains

Use Q, U=Λ²Q on X=P³ and let S=k+l. For one forward K_k, use the actual F835 resolution O^(k−1)→Q^k→H_s and the torsion-free coker C_k of generic rank k+2. Its twisted dual has free part O(1)^(k−1) and torsion O_ℓ(1−k), on the chain's own ruler. Both chains in F838 have the SAME ruler on each orientation, but are independent summands because their long legs are disjoint.

The generic projected wedge bound is 3n+S+1. If attained, the construction F750/F835 applies verbatim through the vertical generic point (a unit maximal minor). The recovered actual torsion-free native Quot parts are C_k⊕C_l on the left and O(1)^(S−2) on the paired right. The remaining active Quot is on the reduced quadric D: it is a quotient of i_*L^n on the left and of i_*L'^n plus the two chain line sheaves on the right, with L=O_D(3,0) and L'=O_D(0,3) trivial on the right chain ruler (class (0,1)). The exact K-classes of these remaining objects, minus the usual full-M_n active class of F747, are respectively

    −[Q]+3[O] = [O(−1)]−[O],
    S[U]−(S+1)([Q]−[O])−(S−2)[O(1)].

Indeed the left native chain images in K-theory total S[Q]−(S−2)[O]; the right ambient has S extra U copies and the recovered right free part is exactly the stated O(1) sum. No dual of a special Quot has been substituted for its true term-image class.

The resulting ranks on D are (n−1)/2 on the left and (n+1)/2 on the right. Thus even n (including zero) fails already by integrality. Write left and right active normalized quotients E_L,E_R (twist down L or L'), with c1=(A_L,B_L),(A_R,B_R). The exact numerical identities are

    A_L+B_L=A_R+B_R=n+1,
    ch₂(E_L)=−3 B_L,
    ch₂(E_R)=−3 A_R + 2−S.

For verification: the left Δ class on P³ has ch_1,2,3 coefficients (−1,1/2,−1/6); the right has (1,3/2,(1−6S)/6). Under GRR for i:D→X, ch₁(i_*D')=2rank(D'), ch₂(i_*D')=total c1−2rank, ch₃(i_*D')=ch₂(D')−total c1+4rank/3, using normal O_D(2,2). So the changes in the unnormalized ch₂ on D are 0 and 2−S, respectively. Relative determinant sums on D change by −1/2 and 5/2, and after the opposite twists both total degrees increase by 1. This derives the displayed formula without identifying the two orientations.

## 2. Equal divisorial cycles and separated positivity

Fix a proper paired-Quot point by the torus of old widths and both entire chain blocks (arbitrary distinct characters), then take a genuine DVR lift. This is possible because the whole pure block tensor is fixed and only the special point is required equivariant. As in F821/F835 the normalized free parts over D from each old slot are O_D or zero, so have trivial determinants, and the chains have no generic rank on D. Equality of torsion cycles follows the same local F747 comparison: at the generic point of any curve, length(M/ε)=length(M[ε]) for M=Ext¹(H,R). The old width contributions are the actual normalized torsion lengths, blockwise. Each chain's left image Q^k/O^(k−1) is locally free, contributes no Ext¹ on the left, and the map Q^k onto that actual image has globally a subbundle kernel. Hence its dual GAP from the native paired image to H_0* is exactly the entire native right ruler torsion, by dualizing the native image inclusion and identifying the torsion-free paired quotient with the dual of the subbundle kernel. The smaller gap from the limiting paired image to H_0* is the actual retained line quotient, length one or zero. The two ruler contributions belong to disjoint width characters even though their support is the same. Therefore the c1's agree, say (A,B). This is an equality of effective cycles; in particular A,B>=0.

The left quotient is of O_D^n, so F747 positivity implies

    B(A−3) >= 0.

For the right keep the old quotient separate. Let p count chain line summands that survive generically on the ruler. Such a line quotient is the whole line: its kernel would have rank zero inside a locally free rank-one sheaf on the integral ruler. The other summands are supported only in dimension zero, possibly zero. Let v be their total punctual length. The normalized old right quotient is of O_D^n, has c1=(A,B−p), and, by subtracting the two line/punctual classes, has

    ch₂ = −3A − sum_{i not retained}(k_i−1) − v,  (k_1,k_2)=(k,l).

F747 positivity, before discarding the right ordinary kernel's own nonnegative punctual correction, gives

    A(B−p−3) >= sum_{i not retained}(k_i−1)+v.

If A=0 and B>0 the left inequality fails. If B=0 and A>0 the right fails (indeed p=0). Hence A>=3 and B>=p+3. This forces n>=5; n=1,3 drop. At n=5 both must be 3, p=v=0 and k=l=1. Left ordinary kernel has rank three, no punctual defect, and its dual has c₂=0. By width splitting it is exactly the two full slots and one major O_D(−3,−3) (all degrees on one slot from the cross-product formula).

The F756 lifting obstruction now excludes this final case. On the LEFT there are only the two plain input chain images Q (their torsion-free cokernels are fully recovered), in addition to the five old slots. The high targets are the two old full U², with unmodified genuine native Q² tests. Low targets are old plain Q, one old major P with quotient i_*O_D(0,−3), and the two spectator Q. Hom(Q,plain) comes from native maps, Ext¹(U,plain)=0 for old and spectator, and the major's Hom span and Ext injection are precisely F756 / F820. The formal compatible lift gives a forbidden nonzero Hom(U,generic direct sum of Q/Oa). This proves the claimed all-characteristic scope. No exclusion asserted for odd n>=7.

## 3. Delete a B ray: why two genuine chains occur

Fix k>=3. If a surviving pure chain B ray q is removed by substitution, regard it as a functional on the k-dimensional degree<k input algebra. Its kernel is a hyperplane H. On the two-dimensional short pencil (a,b) the projected coefficient map is still multiplication (a+b z):H→k[z]_≤k, injective at EVERY point of P¹_(a:b) because the polynomial is nonzero and the polynomial ring is a domain. Thus the pencil has only forward Kronecker blocks. One direct justification: its bundle cokernel of O(-1)^(k−1)→O^(k+1) is a globally generated rank-two bundle on P¹, so by the splitting theorem is O(k_1)⊕O(k_2) with k_i>=0, k_1+k_2=k−1. Taking H⁰ of the exact sequence shows the k+1 fixed outputs are exactly the full sections of this bundle, and the degree-one evaluation relations are the canonical forward chains. Changing target basis by decomposition of H⁰ and source basis by the resulting evaluation kernel recovers the pencil decomposition without changing coordinates (a,b). There are NO square regular blocks.

A length-zero chain is an unused output line (dual to a linear functional vanishing on both H and zH); equivalently a nonzero row (u_0,...,u_k) has both its consecutive k-subrows multiples of q. If both multiples are nonzero, the overlap recurrence gives homogeneous geometric progression; if one vanishes, only the corresponding endpoint survives. Hence zero length occurs precisely when q is a projective pure evaluation (1,z,...,z^(k−1)), allowing infinity. For k=2 this curve fills P¹ and the statement is vacuous; for k>=3 non-evaluation guarantees both lengths positive.

## 4. Stronger valuation scope from a fixed-tensor scalar gauge

Suppose a primitive B factor has chain projection valuation d<m, with non-evaluation leading direction. If its old projection has valuation <=d, multiply old B by ε^u and old C by ε^(−u), independently leaving ALL chain coordinates fixed, where d<u<m after finite ramification. This fixed-tensor gauge preserves M_n and the chain exactly and loses at most u of approximation order (any cross involves each picked old block at most once). The term now has **pure chain head**, with the original projective chain direction. If old projection valuation was already >d, no gauge needed. Quotient by the actual moving B line (delete one summand); the limit has no cross because the head is pure. By §3 it is M_n plus two positive chains of lengths k1+k2=k−1, giving lower ≥3n+(k−1)+2=3n+k+1 by §§1–2. The remaining terms number only 3n+k, a contradiction. This gauge is necessary: ignoring an original old component of the projected ray would introduce uncontrolled native-to-new crosses in the quotient.

This constraint does not eliminate evaluations (there the quotient has just a single genuine chain), and does not control a B spectator component of valuation ≥m. It complements F837 on C; it does not yet rule out a general saturated single-chain arc.
