# Full-radius polynomial recovery for rectangular cycles in known order

Known cyclic order is sufficient; the bond widths may be unknown. Every original width is at least two. The oracle is promised an ordinary native rectangular trace cycle, with two known marks at distance at least three and residual marginal ranks $r_C<d_C/2$ at each marked raw dimension $d_C$. This is the sharp identifiability range in [the rectangular theorem](HIDDEN-RECTANGULAR-WIDTHS.md). Over sufficiently large native finite fields, exact randomized polynomial arithmetic and oracle queries recover the tensor throughout this entire range.

This algorithm does not use determinant equivalence, a nonsingular observed pencil, or an exponential search of site-chart combinations. It uses univariate finite-field factoring, local polynomial lifting and linear algebra. The [order-discovery note](RECTANGULAR-UNKNOWN-ORDER-ARITHMETIC.md) removes the known-order hypothesis for known far marks.

## Form a square clean reference without fixing away a rectangular path

For target site $X$ pick a nonadjacent passive mark $C$ and take the adjacent site $R$ on the longer path towards $C$, reversing the trace and transposing for this computation if needed so $R$ immediately precedes $X$. After fusing $RX$, that fused site and $C$ are still nonadjacent. Write the physical shapes $R:s\times p,\ X:p\times q$. All other sites stay variable and supply the output coefficient leg. The true map from the fused $s\times q$ matrix and $C$ to that output leg is a linear injection $\Phi$. Indeed two fixed matrix-unit labels at nonadjacent sites are recovered from the adjacent free-site labels in every monomial; any such pair has at least one nonzero monomial by choosing the remaining contracted indices. Thus their output supports are disjoint.

The output coefficient leg is never expanded densely. Take $D=s q d_C$ random product probes on its sites. The resulting row compression restricts injectively to $\Phi$ with high probability: product coordinate probes span the output dual, so some choice gives a nonzero $D\times D$ determinant, a polynomial of degree at most $D(\ell-3)$ in the probe coordinates. Denote the compressed observed matrix at target $X$, mapping the raw pair $R,C$ to these rows, by $A_X$. Its clean map is compressed $\Phi$ composed with $(R\mapsto RX)\otimes I_C$. Every $A_X$ error kills intact $R\otimes W_C$ for the same $C$-subspace of codimension $\le r_C$.

Choose $t=\lceil q/p\rceil$ random raw $X$-references. Their stacked physical rows span the $q$-space generically, so $(R_1,\ldots,R_t)\mapsto\sum_i R_i X_i$ surjects onto $M_{s,q}$. Restrict the stacked raw $R$-domain by a generic known linear injection $\iota: R'\to R^{\oplus t}$, where $\dim R'=s q$. The resulting clean map $\Gamma:R'\to M_{s,q}$ is invertible. Concatenate the observed reference matrices and compose with $\iota\otimes I_C$ to obtain one square observed reference $A_0$ of size $D$. Its clean part $A_0^0$ is invertible, and its error still vanishes on $R'\otimes W_C$. The clean comparison is
```math
         A_X^0=A_0^0(T_X\otimes I_C),
         \qquad T_X=\Gamma^{-1}(R\mapsto RX).
```
The unknown $T_X:R\to R'$ is now rectangular. No physical chart is needed to compute these observations.

## Spectral lists, followed by an exact local selection test

The kernel of $A_0$ is disjoint from $R'\otimes W_C$. Choose a rank-$r_C$ projection $\Pi$ on the raw $C$ domain so $I_{R'}\otimes\Pi$ is injective on this kernel. Such a projection exists by the actual clean kernel, and it can be tested without knowing that kernel. Choose a rank completion $D_0$ through $I_{R'}\otimes\Pi$ that injects the kernel into a complement of $\mathrm{im}A_0$. Then $\widehat A_0=A_0+D_0$ is invertible.

Let $J$ be a basis of $\ker\Pi$ and $L$ a left inverse. Normalize $A_X$ by $\widehat A_0^{-1}$ and group it into $C$-blocks indexed by raw output $R'$ and input $R$. Compose each block with $J$ on inputs and $L$ on outputs. On the same subspace $J^{-1}(W_C\cap\ker\Pi)$, of dimension at least $d_C-2r_C>0$, every compressed block is its corresponding entry of $T_X$ times identity. Sum blocks with independent symbolic weights $u_i v_j$, $u,v$ ranging over $R'$-output and $R$-input dimensions. The resulting characteristic polynomial has the factor
```math
        z-u^{\mathsf T}T_X v
```
to multiplicity at least $d_C-2r_C$. Here is a local extraction that needs only a univariate root factorization, including in small characteristic. Let $\xi=(X,u,v)$ and $f(\xi)=u^{\mathsf T}T_Xv$, of total degree three. The characteristic polynomial is monic in $z$, and monic division gives its true factor $(z-f)^m$ in the polynomial ring, with multiplicity $m>0$. Write the remaining cofactor as $H$. By maximality of $m$, $H(f(\xi),\xi)$ is nonzero. At one random anchor $\xi=a$, the root $f(a)$ is therefore isolated from every cofactor root with high probability: degrees are polynomial and the working field is sufficiently large. Obtain all native roots $\lambda$ and their multiplicities $m_\lambda$ by univariate factoring at $a$.

For each candidate root, use the **same** root branch on every line $\xi=a+t(e-a)$ ending at a coordinate triple $e$. The specialized characteristic polynomial has $t$-degree at most three times its $z$-degree and is obtained by ordinary interpolation and univariate characteristic polynomials. Starting from the coprime split $(z-\lambda)^{m_\lambda}H_\lambda(z,0)$ at $t=0$, lift the two monic factors through $t^{3h+1}$, where $h$ is the largest power of the field characteristic dividing $m_\lambda$. At each degree of $t$, the corrections of bounded $z$-degree are the unique solution to $U H_\lambda(z,0)+(z-\lambda)^{m_\lambda}V=D(z)$ for the known residual $D$; coprimality gives an invertible coefficient system. For the true root the lifted factor equals $(z-f(a+t(e-a)))^m$ to the prescribed precision by this uniqueness. The coefficient of $z^{m-h}$ is $-(m/h)f(a+t(e-a))^h$ because $h$ is a characteristic power. Divide by the nonzero scalar and take coefficientwise inverse Frobenius at the powers $t^{ih}$, $0\le i\le3$, to recover the entire cubic on that line. Evaluate at $t=1$ to obtain the candidate action entry. This works also when the characteristic divides $m$, without a derivative assumption. Each anchor root proposes one whole linear action map by the same procedure at all coordinate triples. The true map is on the list; all maps are tested below. If a candidate's coefficient has inconsistent powers it can be discarded. No majority eigenvalue is needed.

There is also no joint choice across sites. For each candidate map, test that
```math
       A_X-A_0(T_X\otimes I_C)
```
has $C$-marginal rank at most $r_C$, simultaneously for all target basis directions. The genuine action passes since this residual kills $R\otimes W_C$. If $T'_X$ also passes with clean test kernel $W'_C$, take a nonzero $c\in W'_C\cap W_C$. For every raw $R$ and $X$, the difference gives $A_0\big((T_X-T'_X)R\otimes c\big)=0$. But $A_0$ is injective on $R'\otimes W_C$. Hence $T'_X=T_X$. This exact local rank test is on the measured, compressed coefficient arrays. It neither recovers the unknown error support nor requires the two supports to be identical.

## Extract a rectangular chart by a simultaneous intertwiner

For the true candidate, the right action is equivalent to $I_s\otimes X^{\mathsf T}$, with invertible changes of coordinates on input and output. Solve the linear equations in pairs of endomorphisms
```math
          B T_X = T_X A
          \quad\text{for every raw target basis input.}
```
In the true physical gauges their common solution space is exactly
```math
          (A,B)=(U\otimes I_p,\ U\otimes I_q),\qquad U\in M_s.
```
Indeed, comparing each spectator block gives $B_{ij}H=H A_{ij}$ for every rectangular matrix $H$, since $X$ is a full chart. Substituting coordinate matrix units forces both blocks to be the same scalar identity. The pair algebra is therefore a native full matrix algebra and is explicitly available by linear algebra.

A direct finite-field procedure gives a common physical rank-one idempotent in this abstract algebra. Draw a uniform native algebra element, corresponding to a uniform matrix $U\in M_s$. With constant probability $U$ has a simple base-field eigenvalue. For each line the probability it is invariant is $|F|^{-(s-1)}$; conditional on invariance, its eigenvalue is simple with probability that a uniform $(s-1)$-square matrix minus that scalar is invertible. This probability is bounded below by an absolute positive constant. Events of invariance of two distinct lines have probability $|F|^{-2(s-1)}$, because they concern independent columns in a basis extending the two axes. A second-moment bound gives the asserted positive probability. On the input representation, detect such an eigenvalue by a linear factor of multiplicity exactly $p$. A polynomial obtained by the Chinese remainder theorem, one on its primary factor and zero on all others, yields a rank-one idempotent of $M_s$. Evaluate that same polynomial in the two representations. The image dimensions are $p,q$; the relevant minimal polynomial is the same on both multiplicity representations.

The intertwining identity makes every $T_X$ map the first image into the second. Restrict to these known images and choose bases. The resulting $q\times p$ matrix is $X^{\mathsf T}$ in unknown fixed left and right bases. Transpose to get the $p\times q$ physical chart. If the site calculation reversed the original cycle, transpose once more to return to its known orientation. Thus this step supplies the correct chart type, not just a determinant-equivalent class or a list of relative transpose choices.

## Recover junctions by product probes with the passive argument intact

Repeat for all sites. Their recovered charts differ from the true ones only by sandwiches. For an actual adjacent edge, use its known endpoint charts $P,Q$. If the unknown invertible junction is $K$, the cleaned form is $\operatorname{tr}(P K Q M)$, where $M$ is the product on the complementary path. Pick a marked site $B$ outside the two endpoints. Leave it free. For each of $d_B$ product probes choose raw fixed values of the other complementary sites and endpoint vectors $u,v$. Use $P=u e_i^{\mathsf T}$, $Q=e_j v^{\mathsf T}$. The clean scalar is $K_{ij} v^{\mathsf T}M(B)u$. The common map $B\mapsto(v^{\mathsf T}M(B)u)_{\rm probes}$ is invertible generically: for any nonzero physical $B$, coordinate choices along the two ends and all other path sites can read a nonzero coefficient of $B$. There is no assumption that a single fully contracted path context gives an invertible matrix chart of $B$.

Thus the observed map for each $i,j$ is the scalar $K_{ij}$ times the same invertible map, plus noise killing one fixed $W_B$. One reference map has rank $>r_B$, and the unique ratio making another map minus that multiple have rank $\le r_B$ gives the projective coefficient $K_{ij}$, since $2r_B<d_B$. This ratio can be found by factoring one nonzero $(r_B+1)$-minor and testing roots. Recover all exact projective junctions. Fix the overall scalar by the same generic product probes in one marked leg, comparing the observed square map to the known candidate square map by the majority eigenvalue. Validate the two actual error marginals with standard product contractions.

All per-site data and linear systems have polynomial dimension in the given site dimensions and $\ell$. Large effective working fields permit the simultaneous rank witnesses, generic anchors and amplification across sites. If widths are unknown but the order is known, choose one width by trying all integers up to the largest raw dimension, and propagate $d_i=w_{i-1}w_i$ around the cycle. This is polynomial in the explicit input dimensions, and does not require integer factorization. Run the verified procedure for the consistent width assignments; sharp hidden-width uniqueness retains only the true assignment. Unknown order can be recovered first by the separate edge test.

The statement concerns exact ordinary rectangular matrix trace products with separate argument spaces. The only factoring input is standard randomized univariate factorization over an effective finite field. It gives no unrestricted scalar rank bound and no general native isomorphism decision.
