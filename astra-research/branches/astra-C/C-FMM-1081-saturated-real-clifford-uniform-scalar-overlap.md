# C1081. In saturated real Clifford triples all scalar width pairings vanish to full accuracy

Let $T$ be a real Clifford triple of long size $n=4h$, with three skew-orthogonal quaternionic slices $J_1,J_2,J_3$ satisfying $J_1J_2=J_3$ and cyclic permutations. This is equivalent to the $(I,J,K)$ triple of C1078 by an orthogonal output change and a short basis permutation/sign. A hypothetical $r=3n/2$ primitive Laurent approximation $T_\varepsilon=T+O(\varepsilon^m)$ over a real-residue DVR has
$$
 \nu\langle b_i,c_j\rangle\ge m \quad\text{for all }i,j
$$
in the fixed long orthogonal frame, **including all diagonals, without assuming poles are equal or maximal**. Hence its maximal pole must satisfy $P\ge m$. This is a structure/pole obstruction, not a proof of rank greater than $3n/2$ or of octonion real border 18.

Identify the short wedge output with the short space using its real volume. Let $\rho(a)$ be the real $3\times3$ cross-product matrix; its restriction to $a^\perp$ is invertible when $a$ is primitive, since the norm reduction is positive. Write
$$
 K_T=\sum_{\ell=1}^3\rho(e_\ell)\otimes J_\ell.
$$
The three squared terms in $K_T^2$ sum to $2I$ as $\sum \rho(e_\ell)^2=-2I$ and $J_\ell^2=-I$. Each paired off-diagonal term is $[\rho(e_\ell),\rho(e_k)]\otimes J_\ell J_k$, giving exactly $K_T$ on summing the three pairs (the two orientation signs cancel). Thus $K_T^2=2I+K_T$ and $K_T^{-1}=(K_T-I)/2$.

For each primitive term define $C_i:w\mapsto w\otimes c_i$ on $a_i^\perp$, and $B_i:(u\otimes x)\mapsto \operatorname{pr}_{a_i^\perp}(u)\langle b_i,x\rangle$. Its wedge map is $C_i D_i B_i$, with $D_i=\eta_i\rho(a_i)|_{a_i^\perp}$, an invertible skew operator on two dimensions over the Laurent field. Since $K_{T_\varepsilon}$ is invertible of size $3n=2r$, its factorization through the sum of those two-dimensional spaces is square and all factors are isomorphisms. Consequently
$$
 B_i K_{T_\varepsilon}^{-1} C_j=\delta_{ij}D_i^{-1}.
$$
The inverse $D_i^{-1}$ is again skew for the induced symmetric pairing. Fix a primitive integral vector $w$ in $a_i^\perp\cap a_j^\perp$; the Laurent subspace has dimension at least one, so primitive normalization is always possible and $\langle w,w\rangle$ is a unit. The displayed inverse identity gives
$\langle w\otimes b_i,K_{T_\varepsilon}^{-1}(w\otimes c_j)\rangle=0$
for all $i,j$, including the diagonal by skew-symmetry. As $K_{T_\varepsilon}^{-1}=K_T^{-1}+O(\varepsilon^m)$, and each $\langle w,\rho(e_\ell)w\rangle$ vanishes, the left side equals $-\langle w,w\rangle\langle b_i,c_j\rangle/2$ modulo $\varepsilon^m$. No division by the angle between the two short factors is performed. This yields the uniform scalar bound.

Finally any real nonzero short slice $X$ gives an invertible target $J_X$ and an integral approximating slice $M_X= C D_X B^T$ congruent to it modulo $\varepsilon^m$. Each diagonal entry of $D_X$ has valuation at least $-P$. Consequently $\nu M_X^s\ge(s-1)m-sP$ by the scalar pairing estimate at each intermediate product. If $P<m$ this goes to positive infinity, contradicting invertibility of every reduced power of $J_X$. This shares an initial mathematical shape with full-matrix F826 but needs neither width gauges nor a controlled pair-cut amplification, and is only about the saturated real three-dimensional Clifford slice problem.
