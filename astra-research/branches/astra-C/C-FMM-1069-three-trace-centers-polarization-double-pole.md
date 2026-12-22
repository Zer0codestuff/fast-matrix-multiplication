# C1069. Three trace-plane centers force double poles unless their axes are orthogonal

Use the C1068 setting: a length $3n+5$ arc approximates the rank-two paired-cut tensor $M_n+S$ to order $m$, each term is primitive up to its scalar pole, and $P$ is the maximum pole. Suppose three reduced short centers in the invertible trace plane $\Pi\setminus D$ are linearly independent. Then **$P\ge2m$ in every characteristic**, so when $P<2m$ the invertible trace-plane short heads are confined to a projective line (possibly empty). There are two proof mechanisms: nonorthogonal triples by scalar-slice polarization (§3), and the orthogonal case by the full wedge constraint (§5). The result is only a minimum-Koszul-length mask constraint, not a rank lower of 24 at $n=6$.

## 1. Three centers already kill the companion on every nontrace short term

For a nontrace head $s$, C1068 §1 makes it rank one. The natural simultaneous conjugation symmetry of $S(X,Y,Z)=\operatorname{tr}(ZXY)$ on the traceless long variables sends any such $s$ projectively to $E_{11}$ (short dual directions conjugate too: use the trace identification). Conjugation preserves $D,\Pi$, and independence of the three trace axes. In that chart C1068's homogeneous lift projected along $s=E_{11}$ to $\Pi$ induces, for a fixed companion vector $(x,y,z)$, the following map in trace coordinates $(a,b,c)$:
$$
 F(a,b,c)=(-a x-c y,\ a y-b x,\ -a z),\qquad
 F=\begin{bmatrix}-x&0&-y\\y&-x&0\\-z&0&0\end{bmatrix}.
$$
Each available trace axis is an invertible eigenline of $F$. For $(x,y,z)\ne0$, its invertible eigenlines never include three noncollinear lines. Indeed its characteristic polynomial is $(\lambda+x)(\lambda^2+x\lambda-yz)$, and the axis $e_b$ is a nilpotent short matrix.

- If $yz\ne0$, the $-x$ eigenspace is the one isotropic axis $e_b$. Each other eigenvalue has at most one eigenline: its $(a,c)$ coordinates satisfy the non-scalar $2\times2$ block, and $b$ is then uniquely determined. Thus there are at most two invertible eigenlines, including if the quadratic is inseparable.
- If $y=0,x\ne0$, the $-x$ eigenspace is a plane, and the 0 eigenspace is only $e_c$, also nilpotent. If $y=x=0$, then $z\ne0$ and all eigenlines lie in the plane $a=0$.
- If $z=0,y\ne0,x=0$, then all eigenlines lie on $e_b$. If $z=0,y\ne0,x\ne0$, the $-x$ eigenspace is only $e_b$ and a 0 eigenvector satisfies $a=-yc/x$, $b=ya/x$, so $a^2+bc=0$ and is nilpotent as well.

Thus the three linear companion-constraint stacks of C1068 §2 already have rank 3 at a nontrace head. They hold modulo $\varepsilon^m$ on the lifted terms, so both companion projections vanish modulo $\varepsilon^m$ by a unit minor. Apply transposition for the other long factor.

## 2. Companion on a trace short term survives only in one matched line pair

Fix integral trace plane lifts $\alpha_1,\alpha_2,\alpha_3$, forming a basis over the DVR. A term with a trace head different from those three rays obeys three independent trace constraints. Precisely, the relation $\alpha_i\wedge a_j\wedge\widetilde L(\alpha_i;b_{S,j})\equiv0$ in C1068 reduces to its trace component with at least one unit coefficient of $\alpha_i\wedge a_j$, so it forces $\operatorname{tr}\widetilde L(\alpha_i;b_{S,j})\equiv0$, provided $a_j$ itself is trace zero modulo $\varepsilon^m$. If the head is invertible, this last hypothesis is C1068 §1. **For a head on the conic this hypothesis need not hold**, so instead use the actual full linear constraints at the residue-field level: at the residue-field specialization its trace is zero, all three trace constraints are independent, and the entire lifted equation stack has a unit minor. This gives both companion projections divisible by $\varepsilon^m$ in the conic case too.

A term whose head lies on $\alpha_i$ is itself trace zero modulo $\varepsilon^m$, by the invertibility of its head and C1068 §1. For the other two centers, therefore, the trace of the lift must vanish modulo $\varepsilon^m$. In the C1062 companion coordinates this is $a_k x+c_k y+b_k z$ on the left and $a_k x+b_k y+c_k z$ on the right, using transposition on the short factor and identification $Y=Z^T$ on the long coordinates. Hence the term belongs, modulo $\varepsilon^m$, to the $i$th matched pair of rank-one long lines induced by the two integral dual bases with rows $(a_k,c_k,b_k)$ and $(a_k,b_k,c_k)$ respectively. No division by the term's short projection is needed beyond the unit wedge coordinate of two distinct head rays.

## 3. Scalar-slice polar form

Evaluate the physical short slice at the identity (the short functional $a+d$) and write its companion component in the two matched long bases. Its off-diagonal entries are exactly
$$
  2 a_i a_j+c_i b_j+b_i c_j.
$$
Indeed in the original retained coordinates the identity slice is $\operatorname{diag}(2,1,1)$, with the two coordinate changes given by the dual rows above. This is the polar form of $a^2+bc$, up to an irrelevant sign for the determinant restricted to $\Pi$.

For a term with any head other than the three selected trace rays, both companion factors are divisible by $\varepsilon^m$, by §§1–2. A term at a selected trace head has the short scalar slice divisible by $\varepsilon^m$ and is on its matched line pair modulo $\varepsilon^m$, so every off-diagonal entry carries another factor of $\varepsilon^m$. Thus if $P<2m$, the entire off-diagonal companion scalar slice must vanish after reduction. This is possible only if the three trace axes are mutually orthogonal for the indicated polar form.

In characteristic two the form is nonzero alternating, so a basis with all off-diagonal entries zero is impossible. In odd characteristic, the three selected invertible axes in an orthogonal basis all have nonzero self-pairing. A fourth, distinct invertible trace ray has at least two nonzero coordinates in this basis; replace one axis corresponding to one of those nonzero coordinates by the fourth ray. The resulting independent triple includes an axis not orthogonal to that ray, contradicting $P<2m$ as before.

This treats every spanning trace-center profile except three orthogonal axes in odd characteristic. The case where the invertible trace heads lie on a projective line (including no such heads), and high-pole arcs even when the criterion applies, are open. This is extra structure within the rank-two mask, not a saturation or full matrix multiplication claim.

## 5. The apparent orthogonal exception is also impossible

The full wedge condition (not only its trace) kills the matched long lines in an orthogonal triple in odd characteristic. Suppose $s$ is one of its axes $\alpha_i$. The two trace constraints above force the residual companion vector on the left into the line dual to $\alpha_i$ and, by pairwise orthogonality and nonzero self-pairing, this line is spanned by $(2a_i,b_i,c_i)$ in $(x,y,z)$ coordinates. For a different center $\alpha_j$, test the other wedge equations. Extend the residue field if needed and simultaneously conjugate to make $\alpha_j=(1,0,0,-1)$; this preserves the pairing, plane, determinant, and all kernel-contraction conditions. Orthogonality makes $a_i=0$, and invertibility gives $b_ic_i\ne0$. At this center the homogeneous lift of $(0,b_i,c_i)$ is $(0,b_i,-c_i,0)$. It is not in the span of $\alpha_j$ and $\alpha_i=(0,b_i,c_i,0)$ because the characteristic is odd and $b_ic_i\ne0$. Hence the complete homogeneous constraint stack has trivial kernel for this term as well. A unit minor lifts the conclusion to order $m$. Use transposition for the other long factor.

**Final form:** in every characteristic, if the invertible trace-plane short heads span their plane, then $P\ge2m$. In characteristic two or for a nonorthogonal independent triple this uses the polarized scalar argument (§3); in odd characteristic for an orthogonal independent triple it uses the full wedge relations above. Therefore if $P<2m$, the invertible trace-plane heads are confined to a projective line (possibly empty); no spanning exception remains. This replaces the provisional exception in the opening statement.
