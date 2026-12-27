# A two-stage projection bound for critical real phase retrieval

## Result and scope

For $n\ge 2$ and a real $(2n-1)\times n$ matrix write $L$ for the largest Euclidean row norm and $\omega$ for the minimum least singular value of an $n$-row block.

**Theorem.** There is an absolute constant $C$ such that
\[
                  \omega(A)\le C L(A)n^{-2-1/1000}.
\]
In fact every full-spark array of these dimensions has two adjacent absolute maximal minors whose ratio is at least $c n^{1+1/1000}$.

Here adjacent means that one row index is exchanged. This is a proposed polynomial improvement. **The universal exponential assertion of [FR-04](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/faca5a23724b8c24a7106120f48169c9e0898981/frames-and-matrix-designs/FR-04/README.md) remains unresolved here.** No lower construction of subexponential decay is claimed.

The starting point is N. Abdul-Hadi, [A power improvement in deterministic instability at the real phase retrieval threshold](https://github.com/nazeeh111/open-mathematics/blob/52dcf81a0ae779fdac4cce3a16a91d40406ee39d/problems/balan-wang/gain.tex), December 2026, an unrefereed manuscript giving the gain $1/32000$. The extrapolation norm, reciprocal determinant sampling, planar coefficient argument, duality method, comparison of slab counts, disjoint patches and final compression are adapted from that work. We give all arguments needed below. Our main change is to generate the rare event in **three** dimensions and only then test it in **twenty-five**. The first step pays just two ratios of reciprocal-volume means. A hinge function of the measurement replaces threshold nets. A shell average permits an order $h-1$ moment in dimension $h$, exactly enough for a multiscale net of all directions. We also strengthen the small-singular-value tail by choosing an exterior label after fixing a pair of rows.

Throughout, constants in $\lesssim,\gtrsim,\asymp$ are absolute and may depend on the fixed dimension ceiling 25. All power comparisons concern sufficiently large $m$.

## 1. Extrapolation and the sampling laws

Let $A$ have $d$ columns and $d+e$ rows, in full spark, with $m=\min(d,e)$ and $\max(d,e)\le 2m$. Let
\[
 Z_B=A_{B^c}A_B^{-1},\qquad
 \mathcal R=\max_{|B|=d}\|Z_B\|_{\infty\to1}.
\]
We prove $\mathcal R\gtrsim m^{3+1/1000}$. Suppose along an unbounded sequence that $\mathcal R\le m^{3+1/1000}$. Put $K=m^{1/980}$.

Right multiplication by any nonsingular matrix preserves every $Z_B$ and changes all absolute maximal minors $p_B$ by the same factor. Complete a column-orthonormal representative to an orthogonal matrix using a complementary array $A'$ with $e$ columns. Then $p'_{B^c}=c_A p_B$, since the complementary square blocks of an orthogonal matrix have equal absolute determinant. Indeed their squared determinants are $\det(I-XX^\top)$ and $\det(I-X^\top X)$ for the same off-diagonal block $X$, equal by block elimination. Orthogonality gives $Z'_{B^c}=-Z_B^\top$, so the dual also has the same $\mathcal R$ by testing against two sign vectors.

A set $F$ of size $d-h$ has level $h$. Define
\[
 E_F=\ker A_F,\quad D_F=\operatorname{avg}_{B\supseteq F,\ |B|=d}p_B,
 \quad S_h=\operatorname{avg}_{|F|=d-h} D_F^{-1}.
\]
At level $h$ draw $F$ with weight $1/D_F$. Expectations are $\mathbb E_h$. Additional lists are uniform, ordered, distinct and outside the current set unless specified. For a list $Y$ of length $j\le h$ put $V_F(Y)=D_{F\cup Y}/D_F$. Counting nested sets in the two orders gives
\[
 \mathbb E_h[f(F,Y)/V_F(Y)]
       =(S_{h-j}/S_h)\mathbb E_{\rm del} f(F,Y).                 \tag{1}
\]
On the right draw the union at level $h-j$ and delete $j$ uniformly ordered labels to recover $F$. Conditional on $F$, the mean of $V_F(Y)$ is one, so $S_{h-j}\ge S_h$. The two level-zero laws correspond by complementation.

Use the norm $N(x)=\|Ax\|_1/(e+1)$. In each $E_F$ of dimension $1\le h\le25$ use Euclidean coordinates uniformly equivalent to $N$. For instance maximize the absolute determinant of a basis from the unit ball of $N$. In these coordinates $N$ lies between the maximum and sum norms by replacement of one basis vector and the triangle inequality. Restrictions to smaller subspaces inherit the same uniform comparison. Denote the restricted row functionals by vectors $z_j$. For every unit vector $w$,
\[
 \operatorname{avg}_{j\notin F}|\langle z_j,w\rangle|\asymp1,\qquad
 \operatorname{avg}_{j\notin F}\|z_j\|\lesssim1,\qquad
 V_F(Y)\asymp\operatorname{vol}(z_j:j\in Y).                     \tag{2}
\]
Here volume is the square root of the Gram determinant. The first identity follows from the norm, the second by summing on coordinate axes. To see the last, extend $Y$ to a full list. Each new distance from the preceding span has conditional mean bounded above by the length estimate and below by testing a perpendicular unit vector, since excluded rows vanish on it. Full-list volumes are proportional to $p_B$ by a basis adapted to $E_F$. Compare with the extension of the empty list.

For $i\in J$ put $r_{J,i}=D_J/D_{J-i}$. In any of these coordinates with $F\subseteq J-i$, this is comparable to the distance of $z_i$ from the other rows in $J\setminus F$. Thus $r_{B,i}\lesssim r_{J,i}$ on enlarging $J$ to $B$ within this dimension range.

## 2. A planar estimate

At level one let $v_J\in E_J$ have $N(v_J)=1$ and choose a supporting functional $f_J$ of dual norm one with $f_J(v_J)=1$. For $l\notin J$ write $\alpha_i(l)$ for its coefficient at $a_i$ on the basis $J+l$. Set
\[
 G_{J,i}=1+m^{-1}\max_{l\notin J}|\alpha_i(l)| .
\]
In the plane $E_{J-i}$ write $\delta_{J,i}$ for the nearest projective angular gap of the line of $z_i$ among the exterior lines. We need
\[
  (m r_{J,i}\delta_{J,i})^{-1}\lesssim G_{J,i},
       \qquad \operatorname{avg}_{i\in J}G_{J,i}\lesssim K .     \tag{3}
\]
A dual unit functional has coefficient sum in absolute value at most $D=(d+\mathcal R)/(e+1)$ on every basis, by testing all signs. In the plane the restriction $f$ of $f_J$ has bounded norm and perpendicular component to $z_i$ bounded below by its value on $v_J$. For small nearest gap the coefficient $|\det(f,z_l)/\det(z_i,z_l)|$ for the nearest line is $\gtrsim1/(\|z_i\|\delta_{J,i})$. For larger gaps, test a unit direction perpendicular to $f$ in (2). Unless $\|z_i\|\gtrsim m$, some other row has component in that direction comparable to its length, giving the same estimate up to constants. In the exceptional large-length, large-gap case the term one suffices.

For the average fix one $i\in J$ and use this plane for all coefficients. Put $H=J-i$. Extend its coordinate functionals to bounded dual norm on the whole space by Hahn-Banach, writing the pair as $g$. With $u(\theta)=(\cos\theta,\sin\theta)$ write
\[
 a_l/\|z_l\|=u(\theta_l)^\top g+\sum_{k\in H}F_l(k)a_k .
\]
Include antipodes with negated $F_l$. For any two different lines the linear map sending their unit representatives to their $F$ vectors has norm $O(D)$ into the sum norm. In fact its negative gives the coefficients on $H$ of linear combinations of $g$ on the basis extending $H$ by the two rows. Therefore $\|F_l\|_1\lesssim D$ and successive increments in angle have sum norm at most $CD$ times the angular increment. All gaps are $\gtrsim1/(mD)$ by extending a unit functional perpendicular to one row, using the coefficient bound on the other and $\|z_l\|\lesssim m$.

Resolve $f$ along $u(\theta_i)$ and its perpendicular. For $|\theta_l-\theta_i|\le\pi/2$ the image of $f$ under the two-line map is bounded in coordinate $k$ by
\[
 C\bigl(|F_i(k)|+|F_l(k)-F_i(k)|/|\theta_l-\theta_i|\bigr).
\]
The remaining coefficients from $f_J-f^\top g$ on $H$ are fixed with sum norm $O(D)$. In each signed dyadic interval of angular distances $[r,2r]$ the sum of coordinatewise maximal increments is $O(Dr)$ by telescoping along consecutive points. Adding $O(\log m)$ intervals and the original coefficient at $i$ gives $\sum_{k\in J}\max_l|\alpha_k(l)|\lesssim D\log m$. This proves (3) since $D\lesssim m^{2+1/1000}$.

We record two consequences for $P_h=S_1/S_h$ with $1\le h\le25$.
\[
                       P_h\lesssim K^{h-1},\qquad S_0/S_1\lesssim K .
                                                                    \tag{4}
\]
For the first, it suffices to bound each $S_{h-1}/S_h$ by $O(K)$ for $2\le h\le25$. Take a level-$(h-1)$ set $F$, add $h-2$ rows to get $J$ and average over $i\in F$. By (2), (3) and Jensen the average of $r_{F,i}\delta_{J,i}$ is $\gtrsim1/(mK)$. Sample $F$ at its level with uniform additions. Cancelling $r_{F,i}$ against its weight gives $S_h/S_{h-1}$ times the mean gap after drawing $F-i$ at level $h$, making the other additions first, then choosing $i$ uniformly. Nearest gaps in the resulting plane sum to at most $\pi$, so this is $O(S_h/(m S_{h-1}))$. Iterate.

For the second assertion we prove, with $B$ at level zero and $i$ uniform in $B$, for $0\le f\le1$,
\[
   (S_0/S_1)\mathbb E_0 f(B-i)\lesssim K(\mathbb E_1 f)^{1/2}. \tag{5}
\]
At level two use $w_i=1/(m\|z_i\|)$, $f_i=f(H+i)$, $\delta_i=\delta_{H+i,i}$ and $U(f)=\sum_i w_i^2 f_i/\delta_i$. From (1) to (3),
$\mathbb E_2 U(f)\lesssim P_2 m^{1/1000}\log(m)\,\mathbb E_1 f$, since $w_i/\delta_i\lesssim G_{H+i,i}$ and $m w_i\asymp 1/V_H(i)$. In detail, averaging $w_i G_{H+i,i}f_i$ and summing over the exterior labels gives at most a constant times $P_2\mathbb E_1[f(J)\operatorname{avg}_{i\in J}G_{J,i}]$ by (1). Here we retain the $O(m^{1/1000}\log m)$ estimate before absorption into $K$. For projective distances $\Delta_{ij}\in[r,2r]$, disjoint intervals about the lines of lengths $\delta_j$ give $\sum_{j:\Delta_{ij}\in[r,2r]}\delta_j\lesssim r$. Cauchy-Schwarz, splitting the summand into $w_i f_i\sqrt{\delta_j/\delta_i}$ and $w_j\sqrt{\delta_i/\delta_j}$, gives
\[
       \sum_{\Delta_{ij}\in[r,2r]} w_i w_j f_i/\sin\Delta_{ij}
                  \lesssim \sqrt{U(f)U(1)} .
\]
Sum the $O(\log m)$ ranges and take expectations. The left side over all ranges is comparable by (1),(2) to $(S_0/S_2)\mathbb E_0 f(B-i)$. Since $m^{1/1000}\log^2(m)\lesssim K$, division by $P_2$ proves (5). Use $f=1$ for (4).


## 3. A tail bound from the two complementary arrays

For $B$ at level zero, $i,k$ distinct uniform in $B$, we claim
\[
          \Pr_0(r_{B,i}\le a r_{B,k})\lesssim K^2 a^{1/5}
                        \quad(0<a\le1).                         \tag{6}
\]
For uniform $l\notin B$ write $\gamma_{li}=p_{B-i+l}/D_{B-i}=r_{B,i}|(Z_B)_{li}|$. Define primed quantities using $B^c$ in the dual. For fixed $B,i$ the average of $\gamma_{li}$ over $l$ is at most two, by the definition of $D_{B-i}$. The same statement holds on the dual side with indices reversed. For the lower tail apply (5) with $f(J)$ the fraction of $l\notin J$ with $p_{J+l}/D_J\le b$. By (1), $\mathbb E_1 f\le b S_0/S_1$, so $\Pr_0(\gamma_{li}\le b)\lesssim K\sqrt b$, allowing for omission of one label. This holds for the dual as well.

The identity
\[
         r_{B,i}/r_{B,k}
       =\gamma_{li}\gamma'_{kl}/(\gamma_{lk}\gamma'_{il})
\]
holds for **every** $l\notin B$. For each fixed $B,i,k$, at least half the $l$ satisfy $\gamma_{lk}\le4$. On the event in (6), each of these labels must have $\gamma_{li}\le 3a^{2/5}$, $\gamma'_{kl}\le 3a^{2/5}$, or $\gamma'_{il}\ge a^{-1/5}$. Indeed otherwise the quotient exceeds $9a/4$. Averaging and applying the two lower tails and Markov on the dual upper tail proves (6).

For $1\le j<h\le25$, with $Z$ the $j$ restricted rows of a uniform list $Y$ in $E_F$, we obtain
\[
   \mathbb E_h\frac{\mathbf 1_{\{\sigma_{\min}(Z)\le a\}}}{V_F(Y)}
                   \lesssim P_h K^3 a^{1/5}.                    \tag{7}
\]
Here the minimum is over the $j$ singular values. To prove this take $J$ at any level $u$ from 1 to 24 and a uniform $i\in J$. Complete $J$ by a uniform list $W$ of $u$ rows with first element $k$, obtaining $B$. For each $J$ all these rows in $E_J$ have bounded length with probability at least $1/2$ by (2). On this event $V_J(W)\lesssim\min(1,r_{B,k})$ by factoring off $k$. If $r_{J,i}\le a$, also $r_{B,i}\lesssim a$. More explicitly, on the bounded-length event with $r_{J,i}\le a$ we have $V_J(W)\lesssim\min(1,a r_{B,k}/r_{B,i})$. Multiply by $1/V_J(W)$ and average. Therefore (1) gives
\[
 \Pr_u(r_{J,i}\le a)\lesssim (S_0/S_u)
     \mathbb E_0 \min(1,a r_{B,k}/r_{B,i})
       \lesssim (S_0/S_u)K^2 a^{1/5}.
\]
In the deletion law $i,k$ are a uniform ordered pair, and the last bound follows by integrating (6) at $a/t$ over $0<t<1$. A minimizing unit row combination for $Z$ has some coefficient of magnitude at least $1/\sqrt j$. Thus one row lies within $\sqrt j\,a$ of the span of the others. By (2) its $r_{F\cup Y,i}$ is $O(a)$. Apply (1) with $u=h-j$, take a union bound and use (4). This proves (7).

## 4. Slab counts at the critical moment

We use $h=3,25$ and $q=h-1$. Given $F$, draw $y$ uniformly by volume in $1\le\|y\|\le2$ in $E_F$. For $1\le v\le U\le m$ set
\[
 M_v(a)=v^{-1}\sum_{j\notin F}a_j
        \mathbf 1_{\{|m\langle z_j,y\rangle|\le v\}},\qquad M_v=M_v(1).
\]
The marks may depend on $F$ and auxiliary choices independent of $y$. For $|a_j|\le1$,
\[
 \mathbb E M_v^b\lesssim S_{h-b}/S_h\quad (1\le b\le h,\ b\text{ integral}),
 \qquad
 \mathbb E|M_v(a)-M_U(a)|^q
   \lesssim P_h\bigl(v^{-q/2}+K^3(U/m)^{1/5}\bigr).              \tag{8}
\]
These estimates also hold when the Euclidean coordinates depend on extra randomness conditional on $F$, provided (2) holds uniformly. Indeed the probability that a fixed $j$-tuple is in the slab is at most $C(v/m)^j/V_F(Y)$ by change of variables in its span. Summing terms with $j$ distinct labels in the $b$th moment costs $O(v^{j-b}S_{h-j}/S_h)$ by (1).

For the difference, the density of $m Z y$ at $w\in\mathbb R^j$, $j\le q$, is a constant times
\[
 \frac{(4-u^2)_+^{(h-j)/2}-(1-u^2)_+^{(h-j)/2}}
      {m^j\operatorname{vol}(Z)},\qquad
 u=\|Z^\top(ZZ^\top)^{-1}w\|/m .
\]
This follows by slicing the two balls. On the box $|w_i|\le U$ its numerator differs from the value at zero by $O(\min(1,(U/(m\sigma_{\min}(Z)))^2))$. For each multiplicity $b_i$ the integral of the absolute $b_i$th power of $v^{-1}\mathbf 1_{[-v,v]}-U^{-1}\mathbf 1_{[-U,U]}$ is $O(v^{1-b_i})$. At constant density any singleton cancels, leaving $j\le q/2$ and cost $O(P_h v^{-q/2})$. For the density error, integrate (7) at $a=U/(m\sqrt t)$ over $0<t<1$, using (1) if $a>1$. This costs $O(P_h K^3(U/m)^{1/5})$ after summing, as $v^{j-q}\le1$.

We also need the difference estimate uniformly over a sphere of marks. Suppose $a_j(w)$ are bounded and uniformly Lipschitz in $w\in S^{h-1}$, with absolute constants. Then
\[
 \mathbb E\sup_w |M_v(a(w))-M_U(a(w))|^q
 \lesssim (\log m)^q P_h\bigl(v^{-q/2}+K^3(U/m)^{1/5}\bigr)+m^{-2q}. \tag{9}
\]
Take nets of mesh $2^{-b}$ down to $m^{-4}$ with $O(2^{bq})$ points, by packing disjoint small balls in an annulus of thickness proportional to the mesh. Join each point to a nearest parent at the preceding scale. Index the net edges in a fixed orthonormal chart with the same indices for every outcome of the auxiliary choices. For every edge (8) costs the displayed moment bound times $O(2^{-bq})$ by Lipschitz continuity. Sum over edges to bound the moment of the maximum at this scale. Minkowski over the scales, including a bounded initial net, gives (9). The residual is $O(m^{-3})$ by the deterministic count. This is where using a shell in place of a single sphere allows the critical dimension $q=h-1$.

## 5. Creating the event in dimension three

Set
\[
  R=K^{40},\quad T=K^{265},\quad s=K^{-34},\quad
  \eta=K^{-215},\quad \lambda=c_0 K^{-2}
\]
with a sufficiently small fixed $c_0>0$. Draw $H$ at level three. Delete a uniform ordered list $I$ of 22 elements of $H$ to obtain $F$ at level 25. **At this step $F$ does not have the ordinary level-25 law.** Choose the fixed coordinates of $E_F$ from Section 1. Write $z_j$ for the rows there, $x_j$ for their orthogonal projections to $E_H$, and draw $y$ from the three-dimensional shell in $E_H$. Put $\theta=y/\|y\|$. Use only labels outside $H$ with $\|z_j\|\le A_0$ for a large fixed $A_0$. This discards an arbitrarily small constant fraction uniformly in $H,I$ by (2). Slab counts in this section use $x_j$ and labels outside $H$, with $M_v$ including all such labels. Use marks
\[
            a_j(w)=\mathbf 1_{\{\|z_j\|\le A_0\}}
                     (|\langle z_j,w\rangle|-\lambda)_+
\]
for unit $w\in E_H$. The length cutoff in the **larger** space will let us reuse the marks there.

Call an outcome regular if the supremum of the marked difference at $R,T$ is at most $\epsilon/K$ for a small fixed $\epsilon>0$. By (4),(9) its failure probability is $O(K^{-36}\log^2 m)$. Also $\mathbb E M_R\lesssim K$, $\mathbb E M_R^2\lesssim K^2$, $\mathbb E M_R^3\lesssim K^3$ by (4),(8).

In the selection of $i$ we additionally require $\|x_i\|\ge K^{-4}$. This restriction is only on candidates, so the marks themselves need no lower cutoff. For each such retained $R$-slab label $i$ let $w(i)$ be a unit vector perpendicular to $\theta,x_i$ inside the three-space, ignoring a null set. We claim
\[
 \mathbb E\left[R^{-1}\sum_{i\ {\rm retained\ in\ slab}}
                        M_R(a(w(i)))\right]\gtrsim 1 .          \tag{10}
\]
For a uniform distinct pair $i,j$ the probability of failing either upper length cutoff can be made less than $1/4$. The probability that $\|x_i\times x_j\|\le K^{-3}$ is $O(K^{-1})$ by (1),(2),(4). Every remaining pair automatically has $\|x_i\|\ge K^{-3}/A_0>K^{-4}$, and the smaller singular value is $\gtrsim K^{-3}$, so the shell density formula at $j=2$ gives probability $\gtrsim(R/m)^2/\|x_i\times x_j\|$ of joint slab membership. On membership, decomposing both rows along $\theta$ and its perpendicular plane gives
\[
 \|x_i\times x_j\|\le A_0|\langle x_j,w(i)\rangle|+C R/m .
\]
Consequently the expected normalized pair sum before subtracting the threshold is bounded below by an absolute positive constant. The threshold costs at most $\lambda\mathbb E M_R^2\lesssim c_0$. Choose $c_0$ sufficiently small to prove (10).

Discard irregular outcomes at cost $O((\mathbb E M_R^3)^{2/3}\Pr(\text{irregular})^{1/3})=o(1)$. Call a retained slab label eligible when $M_R(a(w(i)))\ge 3\epsilon/K$ on a regular outcome. Ineligible labels there cost at most $3\epsilon\,\mathbb E M_R/K$. Choose $\epsilon$ sufficiently small. For the number $N$ of eligible labels we now have $\mathbb E[(N/R)M_R]\gtrsim1$ and hence $\mathbb E(N/R)^2\gtrsim K^{-2}$.

Bin the projected lines in $\theta^\perp$ into $O(1/s)$ arcs of length at most $s$. Cauchy-Schwarz gives at least $csN^2-N$ ordered distinct eligible pairs in common bins. Each projected length is at least $K^{-4}/2$ because $|\langle x_i,\theta\rangle|\le R/m$. Thus for a pair in one bin the distance of each $x$ from the line of the other is $O(A_0s+K^4 R/m)=O(s)$. Indeed cancel its component along the other projected line with coefficient $O(K^4)$ and bound the two components along $\theta$ by the slab condition.

After division by $R^2$ the expected pair count is $\gtrsim K^{-36}$, since the diagonal costs $O(K/R)$. Exclude pairs for which the two-row matrix in the three-space has least singular value at most $\eta$. The loss is $O(P_3 K^3\eta^{1/5})=O(K^{-38})$ by the shell upper bound and (7).

For a surviving pair $i,l$ put $J=H+i+l$. Let $v$ be a unit normal to the pair in $E_H$ aligned with $\theta$. Then $\|v-\theta\|\lesssim R/(m\eta)$ by orthogonal projection. For $p=i,l$ let $w_p$ be a unit vector in the pair span perpendicular to the other row, and $\rho_p=|\langle x_p,w_p\rangle|$. Thus $\rho_p\lesssim s$, and $w_p$ agrees up to sign with $w(\text{other row})$ to within $O(R/(m\eta))$, by taking normalized cross products with the other row. Regularity and eligibility give marked $T$-slab mass at least $2\epsilon$ times $T/K$ for the latter direction. To justify replacing it by $w_p$, note that the total change is at most $C m R/(m\eta)=O(K^{255})=o(T/K)$. The offsets at $v$ are bounded by $T+O(R/\eta)\le2T$ on those retained labels. Omitting the pair costs only a constant. We have proved for both $p$
\[
 \rho_p\lesssim s,\qquad
 \sum_{j\notin J:\ |m\langle z_j,v\rangle|\le 2T}
               a_j(w_p)\gtrsim T/K.                             \tag{11}
\]

This condition no longer involves the random direction $y$, since it is invariant under either choice of signs for the unit vectors. For each pair its joint slab probability is at most $C(R/m)^2/V_H(i,l)$. Thus the expected normalized count is at most $C\mathbb E_{3,I,i,l}[\mathbf1_{(11)}/V_H(i,l)]$, as there are $O(m^2)$ ordered pairs. The auxiliary list $I$ is uniform conditional on $H$, independent of the uniform exterior pair. Therefore (1) applied at level three converts the count into
\[
  \Pr_{\rm del}(\text{(11) for both labels})\gtrsim K^{-36}/P_3
                                                  \gtrsim K^{-38}. \tag{12}
\]
Here draw $J$ at level one, delete $i,l$ uniformly to get $H$, then delete $I$ uniformly to get $F$. This is precisely uniform ordered deletion of 24 labels from $J$. In particular the coordinates used above are the same fixed coordinates for $F$ as in an application of (1) at level 25.


## 6. Testing the event in dimension twenty-five

Write $Y=I\cup\{i,l\}$ with its recorded order. By (3), conditional on $J$, a product of $b$ distinct uniform $G_{J,a}$ has mean $O(K^b)$ for $b=2,24$, by comparison with sampling with replacement. Markov removes $O(K^{-39})$ probability in imposing both
\[
        G_{J,i}G_{J,l}\le K^{41},\qquad \prod_{a\in Y}G_{J,a}\le K^{63}.
\]
Thus (12) persists and we can choose $p$ with $G_{J,p}\le K^{41/2}$. Abbreviate $G_{J,a}$ by $G_a$. Work in $E_F$. The dual vectors $d_a$ to $(z_a)_{a\in Y}$ in their span satisfy $\|d_a\|\lesssim m G_a$ by (2),(3). In particular $w_p=\pm\rho_p d_p$ since the dual to $p$ annihilates $I$ as well as the other member of the pair. For $j\notin J$ set $u_j=m\langle z_j,v\rangle$, $b_{ja}=\langle z_j,d_a\rangle$. Evaluating $f_J$ in basis $J+j$ on $v,d_a$ gives
\[
       f_J(d_a)=\alpha_a(j)+m f_J(v)b_{ja}/u_j,\qquad
       |b_{ja}|\lesssim G_a |u_j| .                              \tag{13}
\]
Indeed $|f_J(v)|=N(v)\asymp1$ and $u_j\ne0$. In particular
$|\langle z_j,w_p\rangle|\lesssim K^{-34+41/2}|u_j|$.

For a small absolute $\delta>0$ form a patch of directions by normalizing
\[
                   v+\sum_{a\in Y}\xi_a d_a/m,\qquad
                              |\xi_a|\le\delta/G_a .
\]
The perturbation has norm $O(\delta)$, is perpendicular to $v$ and changes every exterior offset by at most $O(\delta)|u_j|$ by (13). At every resulting unit direction $y'$,
\[
 \tfrac12|u_j|\le |m\langle z_j,y'\rangle|\le2|u_j|\quad (j\notin J),
       \qquad |m\langle z_a,y'\rangle|\le\delta/G_a \quad(a\in Y).    \tag{14}
\]
By duality the volume of the $d_a$ is reciprocal to that of the $z_a$, so the normalized surface area is $\gtrsim 1/(m^{24} K^{63} V_F(Y))$. The tangent parametrization $z\mapsto(v+z)/\|v+z\|$ has area factor $(1+\|z\|^2)^{-25/2}$ by differentiation.

For fixed $F$ these patches are disjoint for different unordered $Y$. If a direction belonged to patches for $Y,Y'$, project orthogonally off the rows in their intersection, calling the projection $\Pi$. Take the maximum $M$ of the projected lengths of differing labels multiplied by their own $G$ factors. We have $M\gtrsim1/m$ since each projected length is at least the distance to the other rows in its own list. For $j\in Y'\setminus Y$, (14) gives $|u_j|\le2\delta/G'_j$. Project the expansion
$z_j=(u_j/m)v+\sum_{a\in Y}b_{ja}z_a$ and use (13) to obtain $G'_j\|\Pi z_j\|\lesssim\delta(1/m+M)$. Interchange the lists to bound every differing label. This contradicts the choice of small $\delta$.

Now sample $F$ at level 25 and $y$ in its shell. Count the patches from the retained event, allowing at most $24!$ orders per set and choosing a fixed sign of $v$ for each ordered list. There are $\asymp m^{24}$ ordered lists per $F$. The direction of a uniform shell point is uniform on the sphere. Summing the area bounds and cancelling the number of ordered lists against $m^{24}$ gives a probability at least $cK^{-63}\mathbb E_{25}[\mathbf 1_{\rm retained}/V_F(Y)]$. By (1),(12) the probability of landing above the union is
\[
                             \gtrsim P_{25} K^{-63-38}=P_{25}K^{-101}. \tag{15}
\]
For shell points above a patch, all the marked wide-slab mass in (11) survives at width $8T$ by (14). At width $t=K^{11}$ each exterior label that enters has $|u_j|\le2t$ and hence
$|\langle z_j,w_p\rangle|\lesssim K^{-34+41/2+11}=K^{-5/2}<\lambda$
for large $K$. Its mark is zero. At most 24 other labels contribute, of total normalized mass $O(1/t)$. Therefore the marked difference at $t,8T$ has absolute value $\gtrsim1/K$. These marks are exactly the full-space family of Section 5 with $w$ now ranging over the entire unit sphere in $E_F$. They depend only on $F,w$, even though the witnessing $w_p$ depends on the deleted list.

By (9) with $q=24$ and Markov the probability of this supremum event is at most
\[
 C(\log m)^{24} P_{25}K^{24}
             (K^{-132}+K^{3+(265-980)/5})+O(K^{24}m^{-48})
                       =o(P_{25}K^{-101}).
\]
This contradicts (15) and proves the extrapolation bound. Bounded dimensions can be absorbed in constants since $\mathcal R\ge1$ by considering reciprocal single exchanges. Cramer's rule identifies the absolute entries of $Z_B$ as single-exchange ratios, so their maximum is at least $\mathcal R/(de)$.

## 7. Returning to the original row norm

We include the compression argument to avoid losing a factor $\sqrt n$. The singular case is immediate, so assume full spark. Let $E=\|A\|_F^2>0$. We can impose $\lfloor n/4\rfloor$ row equations $a_i x=0$ so that on their common kernel $\|Ax\|\le4\sqrt{E/n}\|x\|$ for $n\ge4$.

Indeed in the current kernel in orthonormal coordinates put $C=\sum z_i z_i^\top$ for the projected rows. Start at $b=0$ with $I-bC$ positive definite and $\Phi(C,b)=\operatorname{tr}(C(I-bC)^{-1})\le E$. Take $a=b+1/(2E)$. Each summand $\lambda/(1-b\lambda)$ is at most $E$, so $I-aC$ is positive definite and $\Phi(C,a)\le2E$. For unit $u=z_i/\|z_i\|$ from a nonzero row let $C_u$ be compression to $u^\perp$. The cofactor formula gives
$\det(I-a C_u)=\det(I-aC)\langle u,(I-aC)^{-1}u\rangle$.
Logarithmic differentiation shows that compression reduces $\Phi(C,a)$ by
\[
       \frac{\langle u,C(I-aC)^{-2}u\rangle}
            {\langle u,(I-aC)^{-1}u\rangle}.
\]
Summing numerators and denominators separately with weights $\|z_i\|^2$ gives ratio $\partial_a\Phi(C,a)/\Phi(C,a)$, at least $\Phi(C,a)-\Phi(C,b)$ by convexity and the bound $2E$. Some row therefore preserves the invariant with parameter $a$. The final parameter is at least $n/(16E)$, proving the claim.

The remaining array $Y$ on the kernel has $d=n-\lfloor n/4\rfloor$ columns and surplus $e=n-1$, comparable as required. Every square block is invertible by restoring the imposed rows. For a maximizing block and a signal $x$ with $\|Y_B x\|_\infty=1$,
\[
       c n^{3+1/1000}\le\|Y_{B^c}x\|_1
                 \le\sqrt e\,4\sqrt{E/n}\|x\|\lesssim \sqrt n\,L\|x\|.
\]
Restoring the imposed rows gives a square block of $A$ whose output on this signal has Euclidean norm at most $\sqrt d$. Division by $\|x\|$ proves the theorem, with the remaining small dimensions absorbed into the constant.

## 8. Scope, numerical checks and sources

Let $\kappa$ be the largest adjacent ratio. Cramer's rule gives $\kappa\le L/\omega$. Conversely, for $Q=A(A^\top A)^{-1/2}$ we have $L(Q)\le1$ and
$\|Q_B^{-1}\|^2=1+\|Z_B\|^2\le1+n(n-1)\kappa^2$, by expanding $(Q Q_B^{-1})^\top(Q Q_B^{-1})$. Thus a universal exponential lower bound on $\kappa$ is equivalent up to polynomial factors to FR-04. The polynomial lower bound here falls short. In particular (3) and the moment comparison lose powers of the assumed excess in $\mathcal R/m^3$. Substituting exponential excess destroys the scale separation.

The [original conjecture](https://www.cscamm.umd.edu/publications/ACHA2015paper_CS-16-05.pdf#page=16) is Balan and Wang, Conjecture 5.1. The [FR-04 Vandermonde argument](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/faca5a23724b8c24a7106120f48169c9e0898981/frames-and-matrix-designs/FR-04/vandermonde-frames.md) is restricted to specified designs. The [December research record](https://github.com/nazeeh111/open-mathematics/blob/52dcf81a0ae779fdac4cce3a16a91d40406ee39d/problems/balan-wang/status.md) still treats the deterministic exponential bound as open. Its [two-circle manuscript](https://github.com/nazeeh111/open-mathematics/blob/52dcf81a0ae779fdac4cce3a16a91d40406ee39d/problems/balan-wang/elliptic.tex) reports a lower exponential base above 0.47842669. This is a bounded literature check. The argument above uses no unproved assertion from those sources.

For $p=2n-1$ prime congruent to one modulo four, take the Gram matrix $I+C/\sqrt p$ with $C_{ij}=\chi(i-j)$ for the quadratic character modulo $p$ including $\chi(0)=0$. This deletes infinity from the Paley conference construction. The following values refer to that representative, before any projective optimization.

| $n$ | $\omega$ | $\kappa$ | smallest absolute minor | largest absolute minor |
|---:|---:|---:|---:|---:|
| 3 | 0.324919696 | 1.618034 | 0.4702282 | 0.7608452 |
| 7 | 0.054069325 | 7.605551 | 0.0494595 | 0.3761666 |
| 9 | 0.013504329 | 29.930870 | 0.0095664 | 0.2863309 |

At the square orders 9 and 25 (dimensions 5 and 13) the analogous arrays have score zero. In $\mathbb F_r[u]/(u^2-2)$ for $r=3,5$, the difference of indicators of two distinct nonsquare lines through zero has support $2r-2$ and is annihilated by $rI+C$, as checked entrywise. Extending its support to a half set gives a singular block. See also the [general nonprime-field result](https://github.com/nazeeh111/open-mathematics/blob/52dcf81a0ae779fdac4cce3a16a91d40406ee39d/problems/balan-wang/lines.tex).

The ratio of the two last nonzero scores in the table is about 4.004. The [Paley class table of Abdul-Hadi](https://github.com/nazeeh111/open-mathematics/blob/52dcf81a0ae779fdac4cce3a16a91d40406ee39d/problems/balan-wang/orbits.tex) reports original scores about 0.000068443769 at 15 and 0.000004473894 at 19. The drop from 9 to 15 is about 197, versus 64 for an exact constant times $2^{-n}$. No asymptotic conclusion follows. Dimension 11 has $2n-1=21$, which is not a prime power.

The optional NumPy exploration in `explore.py` exhausts all square blocks of each sampled array. In `results.txt` the columns are dimension, design, score, largest adjacent ratio, smallest and largest absolute minor. Gaussian rows are normalized, Chebyshev rows use cosine evaluation at Gauss nodes, and ascent is a short inverse-power-weighted singular-vector search through dimension eight. Only one seeded Gaussian starting point is used per dimension. Small floating-point determinants and optimizer outcomes are exploratory. They do not measure the supremum.

Run `python3 -IB verify.py` for the separate deterministic standard-library checks. The checks cover the power comparisons, finite counting identities, and the displayed Paley table. They do not certify the analytic proof. For the prime orders 5, 13, 17 the program uses all orbits under square dilations and translation. In each case $C^2=pI-J$ with $J$ the all-ones matrix, $C\mathbf1=0$ and $\operatorname{tr} C=0$, so the Gram matrix is positive semidefinite of rank $n$. A threshold $b$ is strictly below a block score exactly when all coefficients of $\det(xI+C_B+\sqrt p(1-b^2)I)$ are positive. All roots are real, so this is equivalent to all being negative. The program performs these comparisons over $\mathbb Q(\sqrt p)$ and checks the unsigned three-term Plücker relations via $(X-Y-Z)^2=4YZ$ for squared products, up to translation. For 29 and 37 it independently verifies one half-set score per order from the cited table using the explicit masks in that manuscript. Those last two tests give upper bounds only and do not replay global optimality.

