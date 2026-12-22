# C960 — Sharp additive quadratic complexity of width-two expanding masks

**Exact formal arithmetic.** Let G be D-regular bipartite on N vertices each side, E=ND, and let θ=λ/D where λ is the centered adjacency operator norm. For the width-two masked matrix product,
\[
 E+2N-O\!\left(N\left(D^{-1/4}+\theta^{2/3}\right)\right)
 \le Q_2(T_{G,2}) \le E+2N.
\]
Thus on any growing-degree family with θ=o(1), the first additive term is sharply 2N, matching Winograd's formula. On affine incidence D=Q, N=Q², λ=√Q, it gives Q³+2Q²−O(Q^{7/4}). The ordinary original-split bilinear lower remains the distinct E+3N−O(N/√D) in C957/B. The statement holds over every field for formal polynomial identities, including formal characteristic two. It does not automatically cover functional agreement over F₂, where squares and linear forms are equal as functions. §8 explains the equivalent arbitrary-depth formal multiplicative-count scope. This is not a hardware, bit-cost, border-rank, or dense exponent result.

## 1. Common-arm plane pencil

Let the quadratic tape have q products and excess s=q−E. After taking homogeneous degree two, its output is W applied to the vector of gate products, with rank W=E by independence of the target edge polynomials. Work over the algebraic closure. At left vertices put $(x_i,y_i)=(A_{i0},A_{i1})$ and at right vertices put $(x_j,y_j)=(B_{j1},-B_{j0})$. The target, up to minus sign, is the graph bracket $x_i y_j-x_j y_i$ as a quadratic polynomial of combined variables.

For each projective line p, the 2N-dimensional linear space $L_p=\{(x_i,y_i)=u_i p\text{ at all vertices}\}$ has zero target. The restricted gate polynomials lie in the s-dimensional kernel of W, so their common affine zeros have a component of dimension at least 2N−s by the dimension theorem for homogeneous affine equations. Their common zero set is exactly a finite union of linear spaces, one for selecting one vanishing arm of each product. Thus for each p some arm selection has rank at most s on $L_p$. The rank cap for any fixed selection is Zariski closed in p by homogeneous minors. A finite union covers the irreducible projective line; **one fixed selection** works for every p. Let Z be its common annihilator. Every gate product vanishes on Z, hence so does the target, and $\dim(Z\cap L_p)\ge2N-s$ for all p.

Let $\delta=\min(1,(2N-s)/N)$. It suffices to rule out $\delta$ larger than a sufficiently large absolute constant times $D^{-1/4}+\theta^{2/3}$. An active vertex is one whose coordinate map from Z to the two lane coordinates is nonzero. On each edge the wedge of the two maps vanishes identically.
- An active neighbor of a rank-two coordinate map is a nonzero scalar multiple: testing a kernel vector added to two independent image vectors first forces containment of kernels, and then the 2×2 induced operator fixes all lines, hence is scalar.
- Two rank-one adjacent maps have the same fixed image line, since otherwise the product of two nonzero linear forms would vanish identically.

Each active component therefore has either rank one with a common fixed lane line, or rank two with every coordinate map proportional to one rank-two map. For generic p avoiding the finitely many fixed rank-one lines, only rank-two components contribute to $Z\cap L_p$, each at most one dimension. There are at least δN such components. One representative per component is an independent set, with arbitrary side choice for each mixed component. For any no-edge sets on opposite sides, centered mixing gives $|X||Y|\le\theta^2N^2$. Since $\theta\ll\delta$, representatives cannot be chosen balanced; choosing all mixed representatives toward the minority side bounds its maximal count by $2\theta^2N/\delta$. Thus at least δN/2 rank-two components are pure singleton vertices on the other side. They have no edges to **any** active vertices on the opposite side, so that entire opposite active side has size $O(\theta^2N/\delta)$ by mixing again.

Assume A is dominant. For all generic p the physical kernel $U_p=\{u:u\otimes p\in Z\cap A\}$ has dimension $k\ge2N-s-O(\theta^2N/\delta)\ge3\delta N/4$, by restricting $Z\cap L_p$ to zero on the opposite active coordinates. If B dominates, transpose and use an invertible linear change of lane parameters. The spaces $U_p$ are the right kernels of the **matrix pencil of the fixed selected arms** on the original physical A row space. Their common physical intersection may vanish and is not used.

## 2. Short polynomial chains and their coefficient span

Use the standard [Kronecker form of matrix pencils](https://gauss.uc3m.es/fdopico/papers/LAA2008-pencilsing.pdf), right singular blocks, over the algebraic closure. A right minimal-index block of index ν uses ν+1 independent physical column directions and contributes one generic-kernel generator
\[
 u_i(p)=\sum_{b=0}^{\nu_i} u_{ib}\,p_0^{\nu_i-b}p_1^b ,
\]
where the $u_{ib}$ are independent within and across blocks (signs absorbed into the basis). Thus $\sum_i(\nu_i+1)\le N$. With $M=\lceil8/\delta\rceil$, discard indices $\nu_i>M$, losing at most $N/(M+2)$ chains. Retain $k'\ge\delta N/2$ independent rows $u_i(p)$ on the generic locus. Define $A_{\rm res}$ as the span in the original left input space of all coefficient vectors $a_{ib}$ of
\[
 A_i(p)=u_i(p)\otimes p
        =\sum_{b=0}^{\nu_i+1} a_{ib}\,p_0^{\nu_i+1-b}p_1^b .
\]
They are independent: within a chain $a_{ib}=u_{ib}\otimes e_0+u_{i,b-1}\otimes e_1$ with missing endpoints zero, and chain physical spaces are disjoint. Each $A_i(p)\in Z\cap A$, so polynomial coefficient extraction in the infinite field gives $A_{\rm res}\subset Z\cap A$. These moving slices span $A_{\rm res}$, so for each nonzero first factor of a restricted decomposition its restriction on a generic moving slice is nonzero.

On $A_{\rm res}$ every chosen arm is pure B. Drop the pure B part from the other arm (the pure-B total is identically zero), giving one ordinary bilinear product per original gate. If $e_{\rm res}$ is output dimension after restricting to $A_{\rm res}$ with B full, select $E-e_{\rm res}$ original output factors independent modulo its image and quotient to kill those slots. The restricted bilinear rank is thus at most $e_{\rm res}+s$.

## 3. Weighted skew on the moving left slice

Fix a physical size-$k'$ pivot set I of $U'_p=\operatorname{span}_i u_i(p)$ on a nonempty open in p. Mark right columns good when they have at least δD/4 neighbors in I. Mixing and $|I|\ge\delta N/2$ give at most $b_0=O(\theta^2N/\delta^2)$ excluded columns. Restrict B to the m=N−b₀ good columns; compare back later by ordinary output rank lift. Denote the actual output image dimension on these inputs by $e_0$. At generic p, each retained neighborhood sees $U'_p$ in dimension at least δD/4 by its distinct pivot row neighbors. With $d=\lfloor\delta D/4\rfloor-1$, choose $d+1$ generic physical rows in $U'_p$ independent on every retained neighborhood. B is concise on its good columns.

Choose $u_0(t)=\sum_i c_i u_i(1,t)$ with generic coefficients, and use $A_0(t)=u_0(t)\otimes p(t)$ with $p(t)=(1,t)$ for a full-support encoding. Adapted skew needs an alternate left input with the **same physical $u_0(t)$** against the annihilating right lane $q(t)=(-t,1)$. Take the derivative
\[
 A'_0(t)=u'_0(t)\otimes p(t)+u_0(t)\otimes(0,1)\in A_{\rm res}.
\]
Against q(t) the first part vanishes and the second pairs to 1, so its physical contraction is that of $u_0(t)$, exactly as $A_0(t)$ against the correct lane (1,0), in all characteristics. In the commuting-diagonal kernel calculation the sole needed property of the alternate diagonal $D'$ is $D' Z_B(v\otimes q)-D_0 Z_B(v\otimes(1,0))\in\ker W$, where $Z_B$ is the right encoder. This identity holds literally on the actual retained output space. The rest of B's previously audited skew algebra is unchanged. With $r_i$ the generic prefix ranks of wrong-lane quotient maps after quotienting $J=D_0 Z_B(\mathbb F^m\otimes q)$, C957's weighted lower becomes
\[
 R_0\ge e_0+2m+(1-j/d)r_j-r_d/d .
\]
If $R_0>e_0+3N$ the desired contradiction is already stronger; otherwise $r_d=O(N)$. Take $j=\lfloor\sqrt D\rfloor<d$. Concavity gives residual maximal increment $\tau_j=O(N/\sqrt D)$, and the same residual tangent gives physical P of codimension $\tau_j$, with Schur space $S=\alpha(U'_p\otimes p)* Z_B(P\otimes q)\subset\ker W$ of dimension at most $m+r_j$.

## 4. Polymerized scalar identity on common stabilizer blocks

Use the common generic Schur support and primitive block idempotents of C957, determined by finitely many projected rank tests; the moving row bases are polynomial in t, so the common-open proof is unchanged. Choose M+3 distinct t on that locus and intersect their physical compression P's to get $V_*$, of codimension $s_*=O(N/(\delta\sqrt D))$ in the good right coordinates. Original indices outside the common support I vanish on $V_*$ in both right lanes by full-support $a_0$ and two different q lines.

For a fixed original block ℓ, i, and $v\in V_*$, the partial tensor satisfies $T_\ell(A_i(p(t)),v\otimes q(t))=0$ at the M+3 nodes. The left side has degree at most $\nu_i+2\le M+2$; hence zero identically. Homogenize. If $G_0(p),G_1(p)$ are its two lane coefficients, $-p_1G_0+p_0G_1=0$, so coprimality yields $G_0=p_0M_i(p,v)$, $G_1=p_1M_i(p,v)$ with $M_i$ homogeneous of degree $\nu_i$ and linear in v. Thus after restriction each block has
\[
 T_\ell(A_i(p),v\otimes q)=(p_0q_0+p_1q_1) M_i(p,v)
\]
for every i,p,v,q. No assumption of the old $M\otimes I_2$ form is made. In its coefficient basis, $a_{ib}, B_0$ gives $F_{ib}(v)$, and $a_{ib},B_1$ gives $F_{i,b-1}(v)$, missing coefficients zero.

## 5. Shifted block surplus

After ordinary output lift on the right restriction, project each surviving block's output factors onto its actual image as in C957: all identities persist. Let e be that image dimension, a the concise A dimension **after** keeping only B lane 0, and b the rank of the physical map $v\mapsto (M_i(p,v))_i$. B lane 0 already gives the full image e, and its physical B concise dimension is b, so $e\le ab$.

The A code in coefficient coordinates of the lane-0 tensor is a subspace $\mathcal V\subset\bigoplus_i\mathbb F[t]_{\le\nu_i}$ of dimension a. Its full companion after restoring lane 1 is $\mathcal V+t\mathcal V$ in the slightly enlarged coefficient space. For any vector-polynomial subspace of degree at most M, this shift increases dimension by at least $a/(M+1)$: choose a leading-term-echelon basis ordered by degree then component. Each occupied component gives a new highest-degree leading monomial upon multiplying by t, and each occupies at most M+1 leading monomials. Restrict B to lane 0 and use **opposite A-mode** rank lift modulo its retained code. With the same output image e this gives $r_\ell-e\ge a/(M+1)$.

Also take any minimal decomposition of the shifted block and choose a generic p and A-vector in span $\{A_i(p)\}_i$ having full support in its term encoding. This is possible because the slices span the full left coefficient space. Its product with the right wrong-lane B encoding is in the block's output kernel. That B encoding has rank at least b: the actual B contraction on $v\otimes q(p)$ is the vector-polynomial tuple $M_i(p',v)$ multiplied by the same nonzero linear factor $p'\cdot q(p)$, injective as polynomial multiplication, with $p'$ a **free** test variable. Hence $r_\ell-e\ge b$. Together these give $r_\ell-e\ge\sqrt{e/(M+1)}$. This B charge uses the output kernel, **not** a same-mode rank lift.

## 6. Global budget and quantitative conclusion

Let the right-restricted output image dimension be $e'$. Ordinary output lift leaves at most $R_0-e_0+e'$ slots. All block images span the e' output, outside-I terms vanish, and $\sum_\ell\sqrt{e_\ell}\le\sqrt{M+1}(R_0-e_0)=O(N/\sqrt\delta)$. Quotient out images of small blocks $e_\ell\le\delta D$. This loses at most $h=O(N\sqrt D)$ output dimensions and retains at most $O(N/(\delta\sqrt D))$ large blocks. Projection onto their original complete blocks keeps exactly those primitive stabilizer idempotents.

If X in $U'_p$ is killed by the original α encoding on large slots, test against common physical right $V_*$ in a correct dual lane; all those outputs lie in the h-space. Physical row pivots for X and column pivots for $V_*$ give at least $D\dim X-D(b_0+s_*)$ independent projected edges. Thus large-coordinate α rank is at least $k'-b_0-s_*-h/D$.

If Y in $V_*$ is killed by original β on large slots in the fixed wrong lane $q(p)$, choose left $U'_{p'}$ for a distinct generic $p'$ pairing nonzero with $q(p)$. Its physical row pivots can be the same I of size $k'$. The projected count against Y's pivot columns is at least $\delta D\,\dim Y/2-\lambda\sqrt{N\dim Y}$ by mixing, and at most h. So $\dim Y=O(h/(\delta D)+\theta^2 N/\delta^2)$, and large-coordinate wrong-lane β rank is at least $m-s_*-\dim Y$.

Kneser on complete original large blocks, compared with product upper $m+r_j$, gives
\[
 r_j\ge k'-O\!\left(N\left(\frac1{\delta\sqrt D}+\frac{\theta^2}{\delta^2}\right)\right).
\]
The two codes are nonzero: $k'\ge\delta N/2$ and the error is small compared with δN under the standing assumption. The skew loss $jr_j/d+r_d/d$ fits the same error. Output lift back from good right columns now gives
\[
 R(T_{G,2}|_{A_{\rm res}})\ge e_{\rm res}+2N+k'
     -O\!\left(N\left(\frac1{\delta\sqrt D}+\frac{\theta^2}{\delta^2}\right)\right).
\]
Compare with the bilinearized $e_{\rm res}+s$. If δ exceeds a sufficiently large absolute constant times $D^{-1/4}+\theta^{2/3}$, the error is smaller than $k'/2$. This gives s>2N, contradiction.

## 7. Exact finite falsification controls and attribution

fmm_C960_shifted_schur_controls.py (SHA 32bebc92…) independently checks shifted-block coefficient and both rank interfaces on 600 mixed-index fixtures, and the derivative cancellation plus chain-basis independence on 600 fixtures, in F₂/F₃/F₅/F₇/F₁₁ including chain exponents above the characteristic. It also checks 210 graph-bracket pivot/upper identities. All checks passed; log SHA abbb3e33…. These are small local controls, not proofs of the asymptotic statement. Independent analytic audit of the core moving-skew, shifted-block and large-code interfaces: branch F, F283, SHA bdb829b3… (read pre-typeset snapshot 87321681…; this rewrite repairs notation).

Primary anchors: C957 and B's full-lane regular proof for fixed-slice Kneser/skew; Kronecker's standard pencil form for polynomial chain basis; [Bläser's survey](https://theoryofcomputing.org/articles/gs005/gs005.pdf) for the classical quadratic upper. No publication.

## 8. Formal arbitrary-depth arithmetic and coordinate deletions

**Formal depth reduction.** Retain degree-0/1/2 parts of every gate in a division-free straight-line program. Each multiplication contributes only one new product of linear parts; its other degree-two terms are scalar multiples of earlier quadratic parts. Hence a formal target of degree 2 can be computed by a quadratic tape of no greater paid multiplication count, and conversely. For formal rational straight-line programs with nonscalar division charged once, translate over the algebraic closure to a common point avoiding all denominator zeros. At a division $\gamma=\alpha/\beta$, $\gamma_2=(\alpha_2-\gamma_0\beta_2-\gamma_1\beta_1)/\beta_0$ again uses one new product (β₀ is nonzero constant). This is a formal result only, not a functional F₂ reduction.

**Coordinate-deletion variant.** Delete an arbitrary set of h edges from the D-regular parent graph, write $\varepsilon=h/(ND)$ and $E'=ND-h$. On retained outputs,
\[
 Q_2\ge E'+2N-O\!\left(N\left[D^{-1/4}+\theta^{2/3}+\sqrt{\varepsilon}\right]\right).
\]
Indeed zero-locus components use only the retained edge equations; for no-edge sets there, the parent graph has at most h edges across them, so mixing gives $|X||Y|/N^2=O(\theta^2+\varepsilon)$. The opposite-active bound is then $O((\theta^2+\varepsilon)N/\delta)=o(\delta N)$ once δ dominates the displayed error scale. Counts for good pivot-neighbor columns and for the right large-code kernel each lose at most h edges, adding $O(\varepsilon N/\delta)$ to the affected estimates; the left large-code test adds at most h/D. The normalized final error becomes $O(1/(\delta\sqrt D)+\theta^2/\delta^2+\varepsilon/\delta)$, still a small fraction of δ. Output lift uses the dimensions of the actual retained tensor. This does **not** address arbitrary linear output quotients, since those do not give each retained edge determinant separately on Z.
