# F385 — A linear real-versus-complex border-rank gap at six fixed modes

For the weighted prism of F384 take \(n=3,\alpha=4,\beta=1,\gamma=4\), and width w. This is a fixed **six-leg** auxiliary tensor family with integer entries among 0,1,4, each leg concise of dimension \(w+2\). Its exact complex geometric border rank is \(3w+2\), but its real Euclidean border rank obeys
\[
             \underline R_{\mathbb R}
             \ \ge\ 3w+2+\left\lceil \frac{3w}{52}\right\rceil .
\]
Thus the gap grows linearly in w with arity and coefficient alphabet fixed. The same lower holds for split base-field Laurent tapes over Q, and \(3w+2\) is attained over \(\mathbb Q(\sqrt{-7})\). The exact real value for all w is not asserted (e.g. scalar w=1 was exact in F384). No dense MM rank/exponent record claim.

More generally for arbitrary n≥3 and real nonzero \(\alpha,\beta,\gamma\) with \(\alpha\beta>0\) and \(\gamma^2>n^2\alpha\beta/4\), the lower is
\[
        nw+2+\left\lceil
               \frac{3w}{4(1+2n(n-1)/(n-2))}
                    \right\rceil ,
\]
against complex border \(nw+2\). All original pair blocks are scalar times the same positive-definite generator form; allowing arbitrary retained subspaces in the F383 minimization is essential.

### 1. No-deletion completion: real defect at least \(3w/4\)

Write the left/right diagonal-block choices as \(A=\operatorname{diag}(D_i)+\alpha J_n\otimes I_w\), \(B=\operatorname{diag}(E_i)+\beta J_n\otimes I_w\), with arbitrary real symmetric \(D_i,E_i\). The cross block of the full completion is \(\gamma I_{nw}\). Its rank by pivoting on that cross block is \(nw+\rho\), \(\rho=\operatorname{rank} C,\ C=AB-\gamma^2 I\) (using BA instead gives equal rank by transposition). Factor \(C=UV^\top\) with both factors having \(\rho\) independent columns and site-block arrays \(U_i,V_i\) of width w in rows. Write \(L_i=\operatorname{im}U_i,\ K_i=\operatorname{im}V_i\). For i≠j the block \(C_{ij}=\beta D_i+\alpha E_j+n\alpha\beta I\) is symmetric.

**Pairwise span claim.** Every \(L_i+L_k\) for distinct i,k is \(\mathbb R^w\). Otherwise choose \(x\ne0\) in its orthogonal complement. All blocks in row i, or row k, have left kernel containing x; for the offdiagonal blocks by symmetry x is also a right-kernel vector. Choose j distinct from i,k and compare \(C_{ij}x=C_{kj}x=0\) to obtain \(D_i x=D_k x\); then \(C_{ki}x=0\) gives \(E_i x=-(\beta/\alpha)D_i x-n\beta x\). Since x is a left null vector of \(C_{ii}\) and \(x^\top C_{ii}x=0\), its exact quadratic value is
\[
 \begin{split}
 x^\top C_{ii} x
 &=-(\beta/\alpha)\|D_i x\|^2 - n\beta\, x^\top D_i x -\gamma^2\|x\|^2\\
 &=-(\beta/\alpha)\|(D_i+n\alpha I/2)x\|^2
       -(\gamma^2-n^2\alpha\beta/4)\|x\|^2<0 .
 \end{split}
\]
Contradiction. The same argument for \(C^\top=BA-\gamma^2I\) (swap the two cliques) proves every distinct \(K_j+K_k\) also spans \(\mathbb R^w\).

**Rank bound from symmetry.** For i≠j, \(\operatorname{im}C_{ij}\subseteq L_i\cap K_j\): this uses symmetry of the offdiagonal block, not symmetry of C. By Sylvester, its dimension is ≥\(\dim L_i+\dim K_j-\rho\). For fixed j and distinct i,k different from j, the two intersections inside \(K_j\) therefore intersect in dimension ≥\(\dim L_i+\dim L_k+\dim K_j-2\rho\). Hence
\[
             w=\dim(L_i+L_k)\le 2\rho-\dim K_j .
\]
This inequality still holds when the lower bound on intersection dimension is negative. Apply it to each j and then use \(K_j+K_k=\mathbb R^w\): \(w\le 2(2\rho-w)\), hence \(\rho\ge3w/4\). It is a real positivity lower and does not apply after replacing the field by C or an indefinite generator pairing.

### 2. Arbitrary subspace deletions cannot erase more than a fixed multiple

Use the F383 minimization. Let retained spaces on matched pair i be \(S_i,T_i\), with deletion costs \(a_i=w-\dim S_i,\ b_i=w-\dim T_i\); total \(\delta=\sum_i(a_i+b_i)\). The retained cross block rank is \(h=\sum_i h_i\), \(h_i\) the rank on \(S_i\times T_i\). Write
\[
       \sigma_i=a_i+b_i+h_i-w\ \ge0,\quad
       \sigma=\sum_i\sigma_i,\quad
       \rho'=r-h\ \ge0,
\]
where r is the retained completion rank. Its **excess objective over nw** is \(u=\delta+r-nw=\sigma+\rho'\). (This u is not unit roundoff.) The left cross radical for site i is \(S_i\cap T_i^\perp\), of dimension \(b_i-\sigma_i\). In the nondegenerate rank-r quotient of the completion its image lies in the annihilator of the whole right collection, whose image spans at least h dimensions. Therefore there is a subspace \(G_i\) of this site radical of dimension ≥\(b_i-\sigma_i-\rho'\) mapping to zero in the full quotient. For j≠i, \(G_i\) then pairs to zero with every retained \(S_j\) via the left clique edge \(\alpha I_w\), so \(G_i\subseteq S_j^\perp\). The \(G_i\) are pairwise orthogonal in the **positive definite** Euclidean generator space because \(G_j\subseteq S_j\). Hence they sum directly, and for each j
\[
      a_j\ \ge \sum_{i\ne j}\dim G_i.
\]
Swap left/right for the dual inequality. Summing both gives
\[
       (n-2)\delta\ \le\ 2(n-1)(\sigma+n\rho')
                      \ \le\ 2n(n-1)u .
\]
No orthogonality/directness over indefinite or extension fields is claimed here.

Any retained symmetric completion can be extended to a full one with rank at most \(r+2\delta\): fill the \(\delta\) removed rows and columns according to the given inter-site pairings, choosing any compatible within-site blocks; a rank increase of at most \(\delta\) for each row and column extension is automatic. This is an upper on the rank of the resulting completion, not a bound on all completions. §1 implies \(r+2\delta\ge nw+3w/4\), hence \(u+\delta\ge3w/4\). Combining gives the displayed lower \(u\ge 3w/[4(1+2n(n-1)/(n-2))]\). Add the two shared corner products according to **exact** F383; n=3 yields \(3w/52\).

### 3. Verified scope

For \(n=3,\alpha=4,\beta=1,\gamma=4\), \(\gamma^2=16>9\). The complex and \(\mathbb Q(\sqrt{-7})\) cap comes from F384 with quadratic \(D^2+12D+64=0\). The geometric upper needs no physical diagonal coefficients (they are completion witnesses). Run python3 f385-replay/verify_real_prism_linear_width_gap.py for exact rational negative-square identities, full completions and coordinate-deletion fixtures; the proof itself allows all real subspace deletions. The exterior lower matrix statistics, F383 exact completion reduction, positivity and \(C_{ij}\) symmetry are independent ingredients. Classical nearby work on [real/complex symmetric completion typical ranks](https://doi.org/10.1016/j.jpaa.2020.106603) does not by itself certify this block-rank lower under simultaneous deletion. No novelty or publication claim beyond bounded prior; no dense-MM consequence.
