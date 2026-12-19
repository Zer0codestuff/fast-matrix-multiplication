# Exact overcomplete reconstruction from only three slices

**Theorem.** Over characteristic zero, let $k\ge1$ and $n>4k$. A generic sum of $r=n+k$ rank-one terms of format $3\times n\times n$ has tensor rank $r$, has a unique minimal decomposition, and can be reconstructed from its three slices by polynomially many exact field operations and one simple-spectrum eigenproblem of size $r$. An equivalent exact algebraic output is given by the characteristic polynomial and rational functions of its roots. The algorithm extends beyond $1.01n$ to ranks just below $1.25n$. Here the rank parameter can itself be read as half the observed commutator rank plus the slice size. This is not a claim about all overcomplete ranks or ordinary matrix multiplication's scalar rank.

[Pascal Koiran, SODA 2025, updated preprint §1.2](https://arxiv.org/pdf/2404.07801#page=4), explicitly identifies efficient generic reconstruction with three slices as open, even at rank $1.01n$. His constructive guarantee is for at least four slices. [Kothari–Moitra–Wein, FOCS 2025, Theorem 2.8](https://arxiv.org/pdf/2411.14344#page=16) reach nearly $2n$ when the small dimension is larger, not with three slices. Their discussion also distinguishes the earlier rank detection result of Persu from reconstruction. [The ICALP 2026 algorithmic Kruskal theorem](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.31/LIPIcs.ICALP.2026.31.html) assumes Kruskal's condition; $3+2n<2(n+k)+2$ for any $k\ge1$. These are specific comparisons to the stated sufficient guarantees, not an exhaustive priority claim. The [endpoint extension](ENDPOINT.md) treats $n=4k\ge8$ with one additional determinant factorization.

## 1. Recover two observable quotient spaces

Normalize an invertible first slice to $I_n$, multiplying the other slices on the right by its inverse. Denote the other normalized slices by $A,B$. A rank-$r$ decomposition with all reference coefficients nonzero writes $A=U D_A V, B=U D_B V, UV=I_n$, with the $D$'s diagonal. In the basis of the columns of $V$ and a basis of $\ker U$, the $D$'s become commuting extensions

    E_A = [ A  L ]   E_B = [ B  M ].
          [ R  X ]         [ S  Y ]

The observable commutator satisfies $C=[A,B]=MR-LS$. Its generic rank is $2k$, verified by the witness below. Let $W,V_0$ be any full-column and full-row frames with $C=WV_0$. Then $\operatorname{im}W=\operatorname{im}L+\operatorname{im}M$, and $\operatorname{row}V_0=\operatorname{row}R+\operatorname{row}S$. In particular $W$ has $2k$ independent columns and $V_0$ has $2k$ independent rows. The rank-$2k$ commutator certifies rank at least $n+k$ by Strassen's bound.

For column coordinates $a,b$ and row coordinates $\alpha,\beta$ in these frames, calculate the following spaces by linear elimination:

    C_L = {(a,b): A W b − B W a lies in im(W)}
    C_R = {(α,β): α V0 A + β V0 B lies in row(V0)}.

These conditions are exactly the upper-right and lower-left commuting equations modulo their unknown hidden blocks. Let $H_L\subseteq C_L$ be the column pairs of the true $L,M$; let $H_R\subseteq C_R$ be the row pairs of the true $-S,R$. Each has dimension $k$. For any compatible hidden bases with $L=Wa, M=Wb, S=-\alpha V_0, R=\beta V_0$,

    [a b] [α; β] = I_(2k).

Consequently the three observable bilinear forms on $C_R\times C_L$

    G1 = α b,       G2 = β a,       G3 = α a − β b

all vanish on $H_R\times H_L$.

If $n\ge5k$, the witness below gives $\dim C_L=k$ generically, so $H_L=C_L$. Otherwise put $s=5k-n$, with $1\le s<k$. Generically $\dim C_L=\dim C_R=k+s$. In bases adapted to $H_R,H_L$, each linear combination $G$ has a $k\times k$ zero block in the upper left:

    G = [ 0   X ].
        [ Y   Z ]

If $G$ has rank $2s$, both $X$ and $Y$ have rank $s$, and its row space contains $H_L^\perp$. Intersect the row spaces of $G_1+tG_2$ for $t=0,1,\ldots,s$. The witness establishes that these ranks are all $2s$ and the intersection has dimension exactly $s$ generically. Its annihilator is $H_L$. This uses only the observed three slices.

## 2. Complete and diagonalize

Choose any basis of the recovered $H_L$ and evaluate it as paired columns $(L,M)$. The full-column matrix $[M,-L]$ uniquely determines $[R;S]$ from $C=MR-LS$. The full-column matrix $[L,-M]$ uniquely determines the stacked blocks $[Y;X]$ from

    A M − B L + L Y − M X = 0.

Check the remaining commuting equations and simultaneously diagonalize $E_A,E_B$. For a simple-spectrum $E_A$ the rank-one spectral projectors give each term: retain their upper-left $n\times n$ corners, and take as slice coefficients (1), the eigenvalue on $E_A$, and the eigenvalue on $E_B$. Undo normalization. Different choices of the hidden basis only simultaneously conjugate the extensions by $\operatorname{diag}(I_n,G)$; they do not change these observed projector corners.

The argument rules out every alternative minimal decomposition, including one that happens to have zero coefficients on the selected reference slice. To compare it with the reconstructed one, choose a generic alternative reference and two other coordinates. Rank-chart and simple-spectrum conditions are open and hold at the original reference of a generic input. Their intersection with the choices avoiding the finitely many reference zeros of both proposed decompositions is nonempty. Both decompositions then must yield the unique extension, up to hidden basis. A simple spectrum has unique joint eigenspaces, so they give the same rank-one terms.

Ordinary elimination, formation of the observable bilinear forms, and the $s+1$ intersections have sizes polynomial in $n$. One may stack all row annihilators and solve once. A direct implementation uses $O(n^4)$ operations for recovery of the extension with classical matrix arithmetic. No numerical optimizer and no generic-system solver is required. Eigenvalues can be kept as algebraic roots rather than approximated: for $h(z)=\det(zI-E_A)$, the projector at a root is $\operatorname{adj}(zI-E_A)/h'(z)$; the other eigenvalue is $\operatorname{tr}(E_B P_\lambda)$. This supplies a polynomial-size exact output over the rational quotient $K[z]/(h)$, including without a splitting-field computation. Rational input bit complexity for this output follows by standard rational elimination, determinant interpolation and the extended Euclidean algorithm at these polynomial sizes; it does not assert numerical conditioning.

## 3. Genericity: a moment witness with one shifted overlap

In the diagonal coordinates choose a $k$-dimensional hidden space $H$, with nondegenerate standard dot product, and use $H^\perp$ for the visible space. Let $x,y$ denote diagonal multiplication by pointwise lists of scalars. The true two left off-diagonal spaces are the images of $xH,yH$ modulo $H$; the right spaces are their adjoints under the fixed Gram forms. They have direct sum dimension $2k$ if $H+xH+yH$ has dimension $3k$, and then the commutator has rank $2k$.

Parameterize the two visible columns of a pair in $C_L$ as

    a = P(x u+y v),       b = P(x w+y z),       u,v,w,z in H,

where $P$ is projection to $H^\perp$. Its quotient condition becomes

    x² w + xy(z−u) − y² v = 0 modulo H+xH+yH.                 (1)

Indeed changing representatives by hidden vectors only adds terms from $xH+yH$. Thus a free diagonal $u=z$, $v=w=0$ supplies the true $k$-plane; the excess dimension is the kernel dimension of the second-degree moment map in (1). The corresponding right-coordinate pair under transposition has components $\alpha=(z^T,-w^T), \beta=(-v^T,u^T)$, up to a common nonsingular hidden Gram form. In particular the top-right blocks of $G_1,G_2$ in adapted bases act on the excess space as $w,v$, with the bottom-left blocks their negative transposes up to the same fixed changes of basis. This explains why a shifted overlap proves the rank and row-intersection claims even though the lower-right blocks need not be zero.

For $n=5k$, take a direct sum of $k$ six-coordinate diagonal models, each with a one-dimensional $H$ generated by $mathbf1$. In a block, use the points $(0,0),(1,0),(2,0),(0,1),(0,2),(1,1)$. Evaluation on $1,x,y,x^2,xy,y^2$ is invertible: the two coordinate axes force all but the mixed term to vanish, then $(1,1)$ kills that term. Thus (1) has no excess. For $n>5k$, append visible scalar diagonal slots without changing the rank conditions.

For the tight interior dimension $n=4k+1$, take $r=5k+1$ distinct positive rational numbers $t_i$. Take $H$ to be the evaluations of $1,t^2,\ldots,t^{2k-2}$, and $x=t^{2k}, y=t^{2k+1}$ on these points. The six spaces $H,xH,yH,x^2H,xyH,y^2H$ together involve precisely $5k+1$ distinct monomial exponents; no exponents are shared except the $k-1$ terms in $x^2H\cap y^2H$. Evaluation of the full exponent list is invertible by the generalized Vandermonde property: a polynomial with at most $5k+1$ nonzero monomials cannot vanish at all $5k+1$ distinct positive points $Descartes' rule$. In (1), the excess space has $s=k-1$ coordinates; $w$ and $v$ are the two one-position-shifted injections into $H$. The mixed coordinate $z-u$ is zero there. Therefore the upper-right block of $G_1+tG_2$ is, in fixed bases, the standard pencil with columns $e_1+t e_0, e_2+t e_1,\ldots,e_s+t e_{s-1}$. Its column spaces intersect trivially for $t=0,1,\ldots,s$: the normal vectors are the Vandermonde list with coordinates proportional to $1,-t,\ldots,(-t)^s$. The lower-left blocks are transposes up to sign and fixed invertible changes. Each full form has rank $2s$, and its row intersection is exactly the $s$-dimensional annihilator of the true hidden pair plane.

For intermediate $n=5k-s$, $0<s<k$, use one shifted block with hidden dimension $s+1$, together with $k-s-1$ of the six-coordinate blocks with no excess. Their direct sum preserves the same $s+1$ pencil and exactly the required dimensions.

All these witness rank conditions are witnessed by nonvanishing minors, using a local rational basis chart when computing quotients. The upper bounds for the matrix ranks and lower bounds for the intersections already hold throughout the planted rank-$r$ family from the actual hidden $k$-planes. So the witness proves a nonempty open subset with the claimed equalities. A simple extension spectrum is another nonempty open condition in the same irreducible planted parameter space. Nonemptiness transfers to the rank-one parameterization: the conditions are computed from the observed slices and planted models give actual length-$r$ tensors with invertible first slice. Over characteristic zero the rational witness nonvanishing persists after field extension. This proves generic success without a random-input argument.

## Replay

From this Mac-local directory:

    python3 -B witnesses.py
    python3 -B replay.py
    python3 -B algebraic_output.py

The [witness replay](generic-witnesses.json) checks the selected quotient and pencil intersection dimensions. The [reconstruction replay](recovered-examples.json) starts from only the observed normalized slices and checks the full tensor coefficients using exact rational projectors. All computations here concern ordinary tensor algebra and general-purpose matrix multiplication research. No result or code has been published.

The [root-free reconstruction](algebraic-decomposition.json) gives the full exact rank-11 answer for one 3-by-9-by-9 fixture. Each root of the saved univariate polynomial gives one term. It checks the resulting tensor with algebraic traces directly, without decomposing the characteristic polynomial, on all 243 coefficients.

[Rank versus border rank](GAP.md): doubling one evaluation point gives explicit tensors on the same recovery chart with exact rank one above border rank and linear degeneration.
