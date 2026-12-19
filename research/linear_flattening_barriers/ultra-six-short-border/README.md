# Polynomial-bit integer tensors with a growing Koszul gap

**Theorem.** There is an infinite deterministic family of integer \(3\times N\times N\) tensors whose entries can be written in binary in time polynomial in \(N\). Every ordinary one-mode Koszul flattening, even after arbitrary factorwise projections, certifies at most \(7N/6\), and the strongest one attains \(7N/6\). Their geometric border rank is at least
\[
 7N/6+\Omega\!\left(\sqrt{\log N/\log\log N}\right).
\]
There is also a simple family with entries of modulus at most two, \(N\ge18\) divisible by six, with the same exact one-mode ceiling \(7N/6\) and border rank at least \(7N/6+1\).

The qualitative advance over the [linear-gap family](../ultra-six-koszul-gap/README.md) is polynomial binary length and deterministic polynomial-time generation in the actual ambient dimension. The linear-gap proof established polynomial arithmetic circuit size but allowed enormously larger expanded integers. This new theorem is not a linear gap with polynomial-bit entries and does not concern all linear flattenings. By comparison, the [Lovitz cubic construction](https://arxiv.org/abs/2610.08504) treats all linear flattenings in cubic format, and [Tensor rank and dimension expanders](https://arxiv.org/abs/2511.02670) applies dimension spreading directly to many-slice tensors. Here the spreading maps are encoded in a *Koszul nullspace* for exactly three slices.

## 1. Substitution via the Koszul nullspace

Let \(G=[A,B]\) for a triple \(T=(I,A,B)\) of square slices of size \(N\), with rank \(s\). Let \(C\) be a row basis of the left nullspace of \(G\). The left nullspace of the three-slice Koszul matrix is the graph
\[
  \{(C^{\mathsf T}u,A^{\mathsf T}C^{\mathsf T}u,B^{\mathsf T}C^{\mathsf T}u):u\in K^{N-s}\}.
\]
The usual block skew matrix verifies this by substitution; its rank is \(2N+s\).

Project the row factor along a \(j\)-plane \(U\). Write
\[
 \rho(U)=\dim(CU+CAU+CBU).
\]
Restricting the graph to covectors annihilating the removed row factor gives new left nullity \(N-s-\rho(U)\). The projected Koszul matrix therefore has exact rank \(2N+s-3j+\rho(U)\). Border substitution gives
\[
 \underline R(T)\ \ge\ j+\min_{\dim U=j}\underline R(T/U)\
 \ge\ \left\lceil N+\frac{s}{2}
   +\frac{\min_{\dim U=j}\rho(U)-j}{2}\right\rceil.             \tag{1}
\]
For the first inequality, in a length-\(r\) decomposition of a nearby tensor with a full row factor, select \(j\) independent row vectors of summands, quotient by their span, and discard those summands. A subsequence of their \(j\)-planes converges in the compact complex Grassmannian, yielding a length-\((r-j)\) border decomposition of the limiting quotient. Full row dimension is automatic near a tensor with an identity slice. This also explains why (1) is not itself a single projected Koszul certificate.

## 2. Turning an arbitrary spread triple into this nullspace

Start with three rectangular \(d\times n\) maps \(C_0,F_0,H_0\), where \(d=2m,n=3m\), on the open chart whose leading \(d\times d\) block of \(C_0\) is invertible. Make the same invertible domain change in all three maps to normalize \(C=[I_d,0]\) and obtain \(F,H\). Their dimension-spreading property is unchanged. Choose \(A,B\) with top row blocks \(F,H\). The bottom blocks \(A_b,B_b\) of size \(m\times n\) are the unique solution of
\[
 [F_R,-H_R]\binom{B_b}{A_b}=H_LF-F_LH,
\]
when the square coefficient matrix is invertible. Here \(L,R\) denote first \(d\) and last \(m\) columns. This equation is precisely \(C[A,B]=0\). When the bottom-right \(m\times m\) commutator minor is nonzero, \(C\) is exactly the required row basis in Section 1.

## 3. A direct coefficient-two construction

Let \(m\) be even and \(d=2m\). Identify the domain with pairs \((g,u)\), where \(g\) is a polynomial of degree less than \(d\) and \(u\) is in the span of \(x^q\) for \(q\) in
\[
 J=\{0,1,4,5,\dots,d-4,d-3\}.
\]
Define \(h=u-g_{d-1}x^{d-2}\), \(f=-xg-x^2h\), and set \(C(g,u)=g,\ F(g,u)=f,\ H(g,u)=h\). The top powers cancel and all outputs have degree less than \(d\). There is no nonzero vector on which \(g,f,h\) span a line: otherwise \(f+xg+x^2h=0\) would give a product of two nonzero polynomials equal to zero. These outputs span at least a two-plane on every nonzero vector, so (1) for \(j=1\) gives a gain of one over \(\lceil n+s/2\rceil\) when \(s=m\) is even.

The bottom equation of Section 2 is a signed permutation system because \(J\) and \(J+2\) partition the coordinate indices. To check its commutator rank for all dimensions, the last \(m\) coordinates are ordered in pairs \(u_q,u_{q+1}\) with \(q=0,4,\dots,d-4\). On each nonfinal pair the bottom-right blocks of \(A,B\) are respectively
\[
 \begin{bmatrix}0&0\\-1&0\end{bmatrix},\qquad
 \begin{bmatrix}0&-1\\0&0\end{bmatrix}
\]
and there are no bottom-left entries. In the final pair the upper-right entry of the displayed \(B\) block is \(-2\), and the two bottom-left rows of \(B\) are \(-e_{g_{d-2}}^{\mathsf T},e_{g_{d-1}}^{\mathsf T}\), respectively; \(A\)'s bottom-left rows are zero. Substitution gives the bottom-right commutator diagonal \((-1,1,\dots,-1,1,-3,3)\), so \(s=m\). The matrices themselves have coefficients of modulus at most two.

## 4. Generic spreading seeds and replication

Fix \(m\) divisible by four; seek \(n=3m \to d=2m\) maps with \(\rho(U)\ge\lceil5j/4\rceil\) whenever \(1\le j=\dim U\le m/4\). For each such \(j\) put \(\ell=\lceil5j/4\rceil-1\). Triples of maps with a bad \(j\)-plane satisfy three conditions of sending some \(j\)-plane into some \(\ell\)-plane. The incidence has dimension at most
\[
 D-\delta_j,\quad D=3dn,\quad
 \delta_j=3j(d-\ell)-j(n-j)-\ell(d-\ell)>mj/5.
\]
Indeed the two planes cost \(j(n-j)+\ell(d-\ell)\) parameters and impose \(3j(d-\ell)\) independent linear conditions on map entries. For the inequality, \(\ell<5j/4\) gives
\(\delta_j>mj/2-19j^2/16\ge 13mj/64>mj/5\). Thus a generic triple is good for all these \(j\). Section 5 deterministically constructs a suitable integer seed with controlled height.

Repeat **the same seed** in \(L\) diagonal blocks. Dimension spreading persists up to \(j=m/4\), independent of \(L\). To see this, use the increasing flag of block-coordinate subspaces. For an input subspace \(U\), its nonzero associated graded pieces \(U_h\) have sizes summing to \(\dim U\). The associated graded pieces of \(C U+F U+H U\) contain \(C U_h+F U_h+H U_h\), since all three maps are block diagonal. Their dimensions sum to at least \(5\dim U/4\) when \(\dim U\le m/4\). Completion can be done separately in each block. Hence \(N=3mL\), \(s=mL=N/3\), and (1) at \(j=m/4\) improves the one-mode ceiling by at least \(m/32\).

To verify the precise one-mode ceiling: on the three-slice axis the first Koszul flattening gives \(N+s/2=7N/6\), the extreme wedge degrees and projections to at most two slices give at most \(N\), and further large-axis projections cannot increase the central Koszul rank. Wedging on a projected large axis of dimension \(h\) gives normalized rank at most \(\min(Nh/(h-p),3h/(p+1))<N+3\), or the swapped expression. If both ratios were at least \(N+3\), adding the resulting bounds on \(h-p,p+1\) would give \(h+1\le h\). For \(N\ge18\), this is below \(7N/6\). Multiplying all three slices by the same nonzero integer clears denominators without changing any ranks.

## 5. Deterministic height control for the seed

This step constructs a point outside all the bad incidences without computing their equations. Each Grassmannian in Section 4 has its standard finitely many graph charts over coordinate planes. On a given chart change bases using permutations and block shears, both with polynomial degree at most one. A matrix carrying the \(j\)-plane into the \(\ell\)-plane then has its bottom-left block zero. Undo the two changes: each bad chart is covered by a degree-at-most-three polynomial map in \(p=D-\delta_j\) variables, with sum of absolute coefficients at most \(dn\) per output entry.

Let \(p_{\mathrm{lin}}=D-3j(d-\ell)\) be the number of free matrix entries on a chart, and \(p_{\mathrm{gr}}=j(n-j)+\ell(d-\ell)\) its number of graph parameters. Each coordinate map is linear in the free matrix entries and degree at most two in the graph parameters. Set
\[
 d_0=D(3D)^{28},\qquad S=(4d_0)^D,\qquad
 \Lambda=\left\lceil\log_2(dn+1)\right\rceil .
\]
Ambient monomials of degree at most \(d_0\) number \(\binom{D+d_0}{D}\). After substitution the possible dimension is at most \(\binom{p_{\mathrm{lin}}+d_0}{p_{\mathrm{lin}}}\binom{p_{\mathrm{gr}}+2d_0}{p_{\mathrm{gr}}}\). The ratio of the first monomial count to the first factor of the second count is at least \((d_0/D)^{D-p_{\mathrm{lin}}}\) by telescoping the binomials. The other factor is at most \((3d_0)^{p_{\mathrm{gr}}}\). Since \(p_{\mathrm{gr}}\le(11/2)mj\) and \(\delta_j>mj/5\), we have \(p_{\mathrm{gr}}<28\delta_j\). Therefore \((d_0/D)^{D-p_{\mathrm{lin}}}>(3d_0)^{p_{\mathrm{gr}}}\), so there is a nonzero dependence. This uses the separate degrees of the chart, not only its total degree.

The integer coefficient matrix entries have modulus at most \((dn)^{d_0}\). Its rank is at most \(S\) using even the coarse total-degree bound. A maximal-minor dependence gives a nonzero polynomial vanishing on that chart, degree at most \(d_0\), whose coefficient sum has base-two logarithm at most \(S^2+S+\Lambda d_0 S\): select at most \(S+1\) columns and bound their determinants by \(S!(dn)^{d_0 S}\). The same bounds hold for each chart individually. No factor for the number of charts is necessary in the specialization.

Also require three nonzero polynomials for the open conditions of Section 2: \(c=\det(C_{0,L})\); \(\det J_0\), where \(J_0=[\widetilde F_R,-\widetilde H_R]\), \(\widetilde F=cF,\widetilde H=cH\); and the bottom-right commutator minor after clearing denominators. These are nonzero by the coefficient-two witness. Explicitly
\[
 \widetilde F_L=F_{0,L}\operatorname{adj}(C_{0,L}),\quad
 \widetilde F_R=cF_{0,R}-F_{0,L}\operatorname{adj}(C_{0,L})C_{0,R},
\]
and similarly for \(H\). The scaled \(A,B\) with common denominator \(c\det J_0\) have top blocks \(\det J_0\,\widetilde F,\det J_0\,\widetilde H\), and bottom blocks from
\(\operatorname{adj}(J_0)(\widetilde H_L\widetilde F-\widetilde F_L\widetilde H)\).
Each entry has degree at most \((d+1)^2\); the required commutator minor has degree at most \(2m(d+1)^2\). The sum of absolute coefficients of an entry of \(\widetilde F,\widetilde H\) is at most \(K_0=2d^2d!\); determinant expansion and matrix multiplication then bound the coefficient sum of each scaled entry by \(2d^2d!K_0^{d+1}\). In particular all three open-condition polynomials have degree below \((n+1)^4\) and base-two logarithmic coefficient sum below \((10n)^6\).

Set
\[
 B_0=1+\max\{d_0,(n+1)^4\},\quad
 \eta=S^2+S+\Lambda d_0S+(10n)^6+1,\quad
 x_i=2^{\eta B_0^i}\quad (0\le i<D).
\]
Use these integers in row-major order in \(C_0,F_0,H_0\). For every nonzero polynomial covered above, substituting \(x_i=t^{B_0^i}\) separates its monomials by base-\(B_0\) expansion. At \(t=2^\eta\) the leading term dominates the others. Therefore the specialized triple meets all the open conditions and lies in none of the bad charts. This argument works over the algebraic closure, not just for rational subspaces.

Finally define \(L=\eta B_0^D\) in Section 4, and take \(N=3mL\). Each seed coordinate has at most \(L+1\) bits. The seed entries after clearing denominators have polynomial bit length in \(N\) by the displayed formulas, and all calculations and writing out the blocks take deterministic time polynomial in \(N\). Since \(\log L=O(m^2\log m)\), the gain \(m/32\) is \(\Omega(\sqrt{\log N/\log\log N})\). The very small asymptotic ratio compared with a linear gap is explicit; the replication is what enables the bit bound and does not multiply the additive gap by the number of blocks.

## 6. Filling all sufficiently large ambient sizes

For a target \(N\) divisible by twelve, choose the largest multiple of four \(m\) with \(3(m+4)L_{m+4}\le N\), using the explicit generator's \(L_m\). Combine seeds of sizes \(3m\) and \(3(m+4)\). Such a block sum of total size \(N\) exists: after dividing sizes by twelve they are consecutive integers \(a=m/4,a+1\), and every integer at least \(a(a-1)\) is their nonnegative combination (choose the residue modulo \(a\) to count the second block). The same block-flag proof preserves the uniform expansion up to \(j=m/4\). Maximality gives \(N<3(m+8)L_{m+8}\), hence the same asymptotic gap, and the condition on \(L_{m+4}\) bounds both seed heights by a polynomial in the given \(N\). Finding \(m\), computing the seeds, and writing out the blocks takes polynomial time in \(N\). This removes the sparseness of the sequence within the multiples of twelve.

For any other sufficiently large \(N\), append an identity-only block of width \(r=N\bmod12\). In the block flag, if \(t\le r\) input dimensions fall in that block, it contributes \(t\) instead of \(5t/4\) to the lower bound on \(\rho\). The lost substitution gain is at most \(r/8=O(1)\) and the Koszul ceiling is now exactly \(7N/6-r/6\). Thus the growing gap holds also at arbitrary sufficiently large sizes.

## Replay

From this directory run:

    python3 -B replay.py | diff -u results.json -
    shasum -a 256 -c SHA256SUMS

The seven exact prime-field cases verify the full Koszul rank and every coordinate-line projection rank by constructing the matrices, then comparing to the null-graph formula. Three coefficient-two cases independently check all 373 projective proportionality directions in their respective fields. Four other cases evaluate the literal gigantic seed choice modularly, then solve the completion system and check the exact commutator rank. The algebraic proof, not sampling, gives the complex border-rank and dimension-spreading conclusions.
