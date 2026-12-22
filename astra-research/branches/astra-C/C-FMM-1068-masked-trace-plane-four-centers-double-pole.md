# C1068. Rank-two paired cut at minimum Koszul length: short-curve accuracy and a double-pole obstruction

Let $T=M_n+S$ have short dimension 4 and equal long dimensions $2n+3$, where $M_n=\langle2,2,n\rangle$ occupies $n$ old widths and $S$ is the trace-zero-to-mod-scalars companion C1062/C1066 (no claim of rank additivity). Let an arc of $r=3n+5$ terms approximate $T$ to order $m>0$ over a DVR $R$ with parameter $\varepsilon$. Write each term as $\varepsilon^{-p_j}u_j a_j\otimes b_j\otimes c_j$ with unit scalar $u_j$ and primitive vectors on all three legs, and $P=\max_j p_j$. Orders of short coordinates and of the two preserved three-dimensional companion factors refer to this normalization. Then, **in every characteristic**:

1. Every term obeys $\nu(D(a_j)\Pi(a_j))\ge m$, where $D=ad-bc$ and $\Pi=a+d$. In particular every first-ray head lies on $D\cup\Pi$; on either branch away from the intersection the relevant branch equation itself vanishes to order $m$, not merely to order $m/(n+1)$.
2. If there are four distinct first-ray heads on $\Pi\setminus D$ with no three collinear in $\Pi$, **every** term has both three-dimensional left and right companion projections divisible by $\varepsilon^m$. In particular $P\ge2m$.

This is a necessary condition on arcs of the rank-two paired-cut mask, including $n=6,r=23$; it does **not** eliminate length 23 in general, bound all poles, or strengthen the full width-eight bound. The characteristic-free lift below matters: the trace-plane complement using the identity fails in characteristic two.

## 1. Deleting a short center and the Smith threshold

Project the short leg along the moving primitive $a_i$, killing its term exactly. The $r-1$ surviving rank-one products yield Koszul rank at most $2(r-1)=6n+8$ over the fraction field, whereas a generic projected native map is square of size $6n+9$ and invertible. Compare the projected approximant to the native $T$ projected along the very same $a_i$, differing in all entries by $\varepsilon^m$. The choice of any unit short coordinate supplies a common integral quotient basis.

Each old projected 6×6 block has determinant $D$ up to a unit in the chart, with a unit 5×5 minor when the center lies on the reduced quadric $D$: this is a single ordinary width, and one checks it at the rank-one center $E_{11}$ by transitivity of the two physical $GL_2$'s. The companion block has determinant $D\Pi$ and a unit 8×8 minor at every point of the cubic (including its conic intersection), by C1062. Hence, if $\nu(D\Pi)<m$, each block inverse has all its poles strictly less than $m$ (also when some factors are units), and an entrywise $O(\varepsilon^m)$ perturbation leaves the product invertible by the elementary unit-perturbation criterion. This contradicts the preceding rank upper. The order statement holds without any assumption of distinctness or purity of the heads.

## 2. Saturation at trace-plane centers away from the conic

Now suppose $a_i(0)\in\Pi\setminus D$. Its native projected wedge matrix has an invertible $(6n+8)\times(6n+8)$ minor. Consequently the perturbed projected wedge of the $r-1$ remaining products has rank exactly $6n+8$. On both sides its wedge image spaces are therefore the direct sums of the individual two-dimensional spaces (over the fraction field). Every one of the term maps annihilates the one-dimensional true kernel, and the dual assertion holds on the other side. This uses full rank of the composite, not a claim that the individual head images are independent after reduction.

By §1, replace $a_i$ by a lift $\alpha_i=(a,b,c,-a)$ on the trace plane modulo $\varepsilon^m$: they differ by $\varepsilon^m$ times an integral vector. Short quotient coordinates are canonically matched up to that order using a unit pivot. The native projected matrix at $\alpha_i$ has rank $6n+8$, and its kernel vector has only companion coordinates. The true kernel is congruent to it modulo $\varepsilon^m$ after unit normalization: solve the same invertible maximal minor for all coefficients of a vector with one fixed coordinate 1. Ditto for the transpose. Thus for each $j\ne i$ the native companion contraction $L_{\alpha_i}(b_{S,j})$ in the projected short space is collinear with the projected $a_j$ **modulo $\varepsilon^m$**, i.e. their wedge vanishes modulo $\varepsilon^m$. No division by the projection of $a_j$ or any term scalar is used, so coalescing centers are allowed. The analogous condition holds for $c_{S,j}$.

## 3. Global companion kernel lift and four-center forcing

In the C1062 coordinate convention the ordinary companion slice matrix is
$\begin{bmatrix}a+d&c&-b\\ b&d&0\\ -c&0&a\end{bmatrix}$.
On $\Pi$, take $\alpha=(a,b,c,-a)$. For companion coordinates $y=(x,y_2,z)$, the native kernel contraction into $A/R\alpha$ is the image of the following **bilinear**, homogeneous vector:
$$
  \widetilde L(\alpha;y)=(b z,\ -b x+a y_2,\ -a z,\ a x+c y_2).
$$
To check, use $a=1,b=p,c=q$ and projected basis $b,c,d$; removing $a$ according to $a=-p b-q c+d$, the three consecutive kernel rows are
$(-p,0,1),(1,0,q),(-p^2,-1-pq,p)$,
whose evaluation at $(x,y_2,z)$ is precisely the quotient of the lift. The polynomial kernel identity then extends to every chart. If $a=0$ and $D\ne0$, $bc\ne0$ and the displayed lift injects modulo $\alpha$ directly; on $a\ne0$ its determinant modulo $\alpha$ is a unit times $D^2$. It therefore provides a primitive representative for §2. For the other leg use the same formula after a fixed duality and short transposition: $S(X,Y,Z)=\operatorname{tr}(ZXY)$ for traceless $Y,Z$; transposing all three inputs exchanges the long legs in this trace pairing. This pairing between the trace-zero space and matrices modulo scalars is perfect also in characteristic two.

Let $s\ne0$ be the reduced short head of term $j$. Consider the stack of linear equations in a companion vector $y$
$$
  \alpha_i\wedge s\wedge\widetilde L(\alpha_i;y)=0,\qquad i\ne j,
$$
for the four special centers reduced to the residue field. If $s\in\Pi$, for each $\alpha_i$ not proportional to $s$ this forces $\operatorname{tr}\widetilde L=a x+b z+c y_2=0$. At most one of the four can be proportional to $s$, and if $j$ is one of the special indices it is exactly that omitted center. Three independent equations force $x=y_2=z=0$.

If $s\notin\Pi$, all four centers are available. Projection along $s$ identifies the quotient by $s$ with $\Pi$, and the constraints say that all four $\alpha_i$ are eigenlines of the one linear map $\Pi\to\Pi$ induced by $\widetilde L(\alpha;y)$. Since no three lines are collinear, a basis of three eigenvectors and the fourth with all coefficients nonzero force this operator to be $\lambda I$. Equivalently $\widetilde L-\lambda\operatorname{id}_\Pi$ viewed as a map to $A$ has rank at most one. Its three columns in coordinates $(a,b,c)$ are
$$
 (-\lambda,y_2,-z,x+\lambda),\qquad (z,-x-\lambda,0,0),\qquad (0,0,-\lambda,y_2).
$$
The last two have disjoint support, so at least one is zero. In either case the other two columns then have disjoint support as well and force $\lambda=x=y_2=z=0$. Thus the linear equation stack has full column rank 3 in each case, **over every field**. The lifts of those equations modulo $\varepsilon^m$ have a unit 3×3 minor; hence $b_{S,j}\equiv0\pmod{\varepsilon^m}$. Apply the transpose version to $c_{S,j}$. Since the restriction to both companion long spaces in $T$ is nonzero, its arc terms cannot all vanish in the special fiber; their orders on this restriction are at least $2m-p_j$, proving $P\ge2m$.

## 4. Controls and limits

The older trace-form replay fmm_C1068_plane_center_eigenline_replay.py checks the four-center linear-rank interface in odd characteristic (25,640 total tests, see exact log). The homogeneous lift, not that replay, establishes characteristic two. C1062 controls the glued-line 8×8 minor behind §1. The proof does not imply the four-center hypothesis, a uniform cap on primitive poles, or ordinary/geometric global rank conclusions. It instead gives an explicit coefficient-and-valuation target: any putative low-pole arc with four plane directions in general position cannot furnish the saturated rank-two mask.
