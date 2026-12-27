# A compulsory five-step degeneration at rectangular width sixteen

Work over an algebraically closed field of characteristic zero or greater
than three. Let $M_t$ denote $\langle 2,2,t\rangle$. Border rank means
Zariski closure of sums of simple tensors. Put $X=\mathbf P^3$,
$i:D=\mathbf P^1\times\mathbf P^1\hookrightarrow X$ the Segre embedding,
$L=\mathcal O_D(3,0)$ and $T_j=i_*L(-j,-j)$. Write $A=T_0$, fix
$P=(\infty,\infty)$ and write $I T_j$ for insertion of its point ideal
on $D$ before pushforward. Powers of sheaves used for multiplicities denote direct sums.
All chain lists below go from quotient to
subobject.

**Theorem.** If the border rank of $M_{16}$ is 48, the extremal
Harder-Narasimhan calculation below, allowing further specializations
of the special fiber, forces the single defect tuple
$$
(h,p,q,d)=(1,1,0,0).
$$
Moreover **each** of the following must occur as a flat special fiber
of a coherent sheaf on $X$ whose generic fiber has a resolution
$0\to\mathcal O_X(-1)^{16}\to\mathcal O_X^{16}\to F\to0$.
Here $Z_n$ denotes the specific torus-equivariant chain described below.
$$
 A^4\oplus I A\oplus I T_1\oplus T_3\oplus T_4,\qquad
 A^4\oplus Z_4,\qquad A^3\oplus Z_5,
$$
$$
 Z_4=[I A,I T_1,T_3,T_4],\qquad Z_5=[A,I A,I T_1,T_3,T_4].
$$
Every adjacent normal map is nonzero. On the finite chart the chains
are cyclic of length four and five in the transverse coordinate. They
are uniquely specified up to isomorphism by the chart description in
section 10. Thus a fifth layer is forced even though the four-step
example by itself uses every nontrivial slope.

**Obstruction.** Neither chain is globally generated. Every extension
$0\to Z_4\to E\to V\to0$ where $V$ is any iterated extension of four
copies of $A$ has $h^1(E(-1))=h^2(E(-1))=2$. The same obstruction applies to
every extension of three such copies by $Z_5$. These assertions rule out
a construction of the generic linear presentation by just continuing
the chain with these pieces. They do **not** preclude smoothing it.
In particular the bound 49, the all-even bound, characteristic three
at 12 and 14, and the choice between 25 and 26 at width eight remain open
in this work.

The starting exterior construction, slope enumeration, and chart
calculation are adapted from the local
[width-sixteen four-step proof](../rectangular-width-sixteen-four-step-obstruction/PROOF.md).
They are included to specify and prove the inputs. The changes retain a linear resolution,
enlarge the extremal choice in section 2a, give the arbitrary-width criterion in sections 5
and 6, and force and analyze the residual chains in sections 7 to 11. No upper-decomposition search is used.

## 1. Exterior map and paired families

In this section only write $P_X$ for the exterior bundle to distinguish
it from the point $P$. Take $U,V$ of dimension two, $W$ of dimension $t=16$,
$X=\mathbf P(U\otimes V)$ parametrizing lines, $Q$ its universal quotient,
$P_X=\Lambda^2 Q=Q^\vee(1)$ up to a constant line. The tensor in question is
$\sum_{ij\alpha}u_iv_j\otimes(v^j w^\alpha)\otimes(u^i w_\alpha)$
in paired bases. Project the first factor to $Q$ and wedge. This gives
$$
 K_0:G=V\otimes W\otimes Q\to F=U^\vee\otimes W\otimes P_X,
 \qquad \xi\mapsto(\sum_j\overline{u_i v_j}\wedge\xi_j)_i .
$$
For each width coordinate the matrix has size six. At the center
$u_0v_0+u_1v_1$ its array of wedge vectors in quotient coordinates is
$((e,f),(g,-e))$ with $e,f,g$ a basis. Its determinant is a unit up to sign.
At $u_0v_0$ the array is $((0,e),(f,g))$, of corank one with missing
output $u^0(f\wedge g)$. These minor calculations are checked in the script.
A simple tensor gives rank at most two at each center. Closedness of
matrix rank thus gives $\underline R(M_t)\ge 3t$.

The determinant per copy has degree two by the universal sequence.
Equivariance and the two calculations identify its divisor with the
reduced rank-one quadric $D$. The adjugate kills the cokernel by its
equation, and at $(\ell,m)\in D$ the missing line is
$\ell^\vee\otimes\Lambda^2((U/\ell)\otimes V)$. Consequently
$\operatorname{coker}K_0=i_*L^t$. Dualizing and twisting by one exchanges
the rulings, since $N=\mathcal O_D(2,2)$ is the normal bundle and
$L^\vee N(1,1)=\mathcal O_D(0,3)$.

Assume equality. Choose a DVR degeneration with general fiber a sum of
$3t$ simple tensors and special tensor $M_t$. Indeed compactify the graph
of the summation map in its parameter coordinates, take a curve through
a point above $M_t$ meeting the graph where the determinant is nonzero
as a section, normalize and complete. Write $\pi$ for the uniformizer and
$K$ for the varying map. On the generic fiber take the sum of the individual
image sheaves in $F$. It is a direct sum since the generic ranks add.
Each image is $Q/\mathcal O_X a$ for the first vector $a$ of a term,
by exactness of the Koszul sequence of its section of $Q$ vanishing at
one regular point. This is reflexive by its resolution and local freeness
off that point. The same description holds for the transposed construction
after twist by one.

Extend both quotients flatly by properness of Quot, with kernels
$H_L\subset F$, $H_R\subset G^\vee$ on the total space, before the
right twist. They contain the images of $K,K^\vee$ by flatness.
Both are reflexive since at special points of codimension at least two
the quotients have depth at least one, and the kernels have depth at
least two. In fact $H_R$ is the image of $H_L^\vee\to G^\vee$ induced
by $G\to H_L$. The latter map of duals is injective by generic
invertibility. Compare the reflexive subobjects in codimension one.
Horizontally this is dualizing the map to the direct sum, where each
individual image is a subbundle of its term's ambient space off its
center. Vertically $K$ is invertible at the generic point of the special
fiber. This proves equality.

Put $\mathcal T=H_L/K(G)$. It is flat because $K_0$ stays injective as
a sheaf map, and generically globally generated by the term description.
On the special fiber $\mathcal T_0=i_*(L\otimes E)$ with
$E\subset\mathcal O_D^t$. The right construction after twist gives
$E_R$ with $L$ replaced by $\mathcal O_D(0,3)$.

Here is the determinant comparison needed to choose a ruling. Write
$D_L=\mathcal O_D^t/E$, $D_R=\mathcal O_D^t/E_R$. At the generic point
of any curve of $D$ the total local ring $A$ is regular of dimension three,
$A_0=A/(\pi)$ is regular of dimension two and the divisor local ring is
a DVR. $H_L$ has projective dimension at most one by reflexivity and
$Z=\operatorname{Ext}^1_A(H_L,A)$ has finite length. Reducing the dual
of a free resolution gives
$$
 0\to H_L^\vee/\pi\to (H_{L,0})^\vee\to Z[\pi]\to0,
 \qquad \operatorname{Ext}^1_{A_0}(H_{L,0},A_0)=Z/\pi Z .
$$
The latter is $\operatorname{Ext}^2_{A_0}(i_*(L\otimes D_L),A_0)$,
of length the torsion length of $D_L$ by the divisor resolution for
its free part and a residue-field composition series for the rest.
The cokernel of $(H_{L,0})^\vee\to G^\vee_0$ is the image of the
restriction
$$
 \mathcal Ext^1_X(i_*L^t,\mathcal O_X)
 \to \mathcal Ext^1_X(i_*(L\otimes E),\mathcal O_X)
$$
by the two exact sequences starting with $G_0$, since $F_0$ is free
locally. Along curves this is restriction of forms with twist $L^\vee N$,
with image $(E^{\rm sat})^\vee$ after removal of the twist. Here
$E^{\rm sat}$ denotes saturation in the trivial bundle. Thus the torsion
of $D_R$ has length $\ell(Z[\pi])=\ell(Z/\pi Z)$, and away from finitely
many points the two torsion-free quotients are
$\mathcal O_D^t/E^{\rm sat}$ and $(E^{\rm sat})^\vee$. Their determinants
agree. Adding the matched torsion divisors proves $c_1(E)=c_1(E_R)$.

Let $c_1(E)=(-a,-b)$, $z=\int_D\operatorname{ch}_2(E)$.
For rank $r$ the Hilbert polynomial of $L\otimes E$ is
$r(n+4)(n+1)-a(n+1)-b(n+4)+z$ by Riemann-Roch.
The generic class of $\mathcal T$ is $3t([Q]-[\mathcal O])-2t[Q]$.
Comparison by the universal sequence gives
$$
 r=8,\qquad a+b=16,\qquad z=3b.
$$
The same argument on the right exchanges $a,b$ after exchanging rulings.
Choose the side with $b\ge8$.


### The linear generic presentation

In fact the generic quotient has a stronger property. In the direct
sum of 48 term images it has the presentation
$$
 (Q^{32}\oplus\mathcal O^{48})\longrightarrow Q^{48}
 \longrightarrow F\longrightarrow0.
$$
The first block is the constant matrix of input factors tensored with
$Q$, by the formula for wedging. It has full column rank because the
generic exterior map is generically invertible. Eliminate it, getting
$\mathcal O^{48}\to Q^{16}$. Lift the constant vector sections of
$Q$ to the universal presentation. This gives
$\mathcal O^{48}\oplus\mathcal O(-1)^{16}\to\mathcal O^{64}$,
generically invertible on $X$. Its constant block therefore has rank
48. Eliminating again gives the asserted injective square linear
presentation. This works over the fraction field.

Such a sheaf is globally generated, is acyclic at twists $-1,-2$, and
is pure and slope semistable for the ratio of linear to quadratic
coefficients of the Hilbert polynomial, here 3. Indeed project from a
point off its determinant surface to $\mathbf P^2$. The projection on
the support is finite and the pushforward is trivial of rank 16. In
coordinates the matrix is $x_3\mathrm{Id}+M(x_0,x_1,x_2)$ after
a constant base change, and elimination of $x_3$ gives a free module
over the other three variables. Finite pushforward preserves Hilbert
polynomials, detects nonzero sheaves and preserves injections. A
subsheaf of a trivial bundle has nonpositive degree by determinants.
This proves the assertion and forbids any two-dimensional quotient
with ratio less than 3.

## 2. Changing the special fiber

We record the deformation argument for use more than once. If a family
with globally generated generic fiber has a special quotient $B\ne0$
with no sections and kernel $A$, another family with the same generic
fiber has special fiber a nonsplit extension of $A$ by $B$. Indeed lift
the quotient flatly over successive $R/(\pi^n)$. Compatible lifts forever
would give a point of Quot over the complete base by taking an affine
neighborhood of the closed point and passing to the inverse limit.
Semicontinuity and constancy of Hilbert polynomial would give a nonzero
generic quotient without sections, which is impossible.

At a failed step from $n$ to $n+1$ take the kernel $\mathcal T'$ on
the total space of the last successful quotient $B_n$. It is flat and
reduces to an extension of $A$ by $B_n[\pi]=B$. For nonsplitting let
$J$ be the preimage of the lifted kernel $A_n$ modulo $\pi^{n+1}$.
Then $J/A$, where $A$ lies in the last layer $\pi^n\mathcal T_{n+1}$,
is killed by $\pi^n$ and is an extension of $A_n$ by $B$. It reduces
to the displayed extension since $A\subset\pi J$ by lifting its
sections locally to $\mathcal T'$ and multiplying by $\pi^n$. Derived
restriction gives $\operatorname{Ext}^1_{X_n}(A_n,B)=
\operatorname{Ext}^1_X(A,B)$ by flatness of $A_n$ over the truncated
base. If the class split, the preimage of the section image in $J$
would lift the kernel with last layer $A$, and quotient with last layer
$B$. Both are flat by the square-zero flatness criterion, contradicting
failure.

For an extension on $X$ of $i_*A$ by $i_*B$, multiplication by the
quadric equation gives a normal map $A\to B(2,2)$. It vanishes exactly
for an extension on $D$. It respects pullback and pushout. For lines
the kernel of the map on extension classes is $H^1(D,B A^\vee)$,
and its cokernel inside $H^0(D,B A^\vee N)$ injects into
$H^2(D,B A^\vee)$ by the local-to-global Ext sequence, using the
local divisor resolution.

Use the Harder-Narasimhan filtration of $E$, recording for each semistable
factor its rank $m$, first Chern class $(-u,-v)$, second character $z_j$
and negative slope $s=(u+v)/m$ in increasing order. We have
$$
 4z_j\le4uv/m=m s^2-(u-v)^2/m.
$$
Indeed $\operatorname{Ext}^2(F,F)=0$ for a semistable factor by duality.
Its endomorphism dimension is at most $m^2$ by refining into stable
factors of equal slope. Between such factors Hom has dimension at most
one, as any nonzero map induces an isomorphism of their stable double
duals. Riemann-Roch gives $\chi(F,F)=m^2+2mz_j-2uv$.

At any cut before $s>3$, the suffix twisted by $L$ has negative maximal
slope, hence no sections. Use the preceding change of family and keep
the result whenever its normal map vanishes. The untwisted new sheaf on
$D$ is a nonsplit extension of prefix by suffix and remains torsion-free.
Its filtration polygon lies on or below the old one in the usual degree
convention by intersecting subsheaves with the suffix and projecting to
the prefix. All $s$ stay nonnegative, initially by the trivial embedding.
The slope-zero piece continues to embed in a trivial bundle by projection
to the old slope-zero piece, using slope vanishing.

### 2a. Closing the class of possible special fibers

Call a sheaf attainable if it is a flat special fiber over a DVR with
a generic linear presentation as above. Completion and extensions of
the fraction field are allowed. The nonsplit-extension argument also
works for every quotient of coefficient ratio below 3, since a flat
lift preserves that ratio.

Attainability is preserved by any further algebraic flat specialization
with attainable fibers on a dense set of closed points. Here are details
so that specializations need not be composed as maps of DVRs.
Work near the desired point with a sufficiently large twist $m$ such
that the sheaves are Castelnuovo-Mumford $m$-regular. Use the open chart of the Quot
scheme of $\mathcal O(-m)^{P_F(m)}$ for quotients with this regularity
and with the standard sections giving a basis after twisting. Here
$P_F$ is the fixed Hilbert polynomial. In this chart take the closure
of the locus of sheaves with a linear presentation. That locus is
constructible by the open parameter set of matrices with nonzero
determinant, its flat family of cokernels, frames of the sections and
Chevalley's theorem. The locus and closure are invariant under all
basis changes. A DVR realizing attainability lifts to this chart by
cohomology and base change and a choice of basis, since regularity is
open. Conversely every closed point of the closure is obtained via a
curve from the constructible locus by taking an irreducible component
and a dense open in it, then normalizing and completing. One can first
lift the generic point to a matrix after a finite field extension,
using a closed point of the finite-type fiber, and extend the valuation.
This proves the assertion by framing a further family locally on the
base. In particular every associated graded of a finite filtration is
attainable by the Rees family, or successively by scaling extension
classes to zero. Pullbacks by projective coordinate changes also
preserve attainability.

For the extremum allow **all** attainable $i_*(L\otimes E)$ with the
fixed numerical data from section 1, $E$ torsion-free, all $s\ge0$
and its slope-zero piece embedding in a trivial bundle. The preceding
zero-normal operation stays in this class. Splitting the HN filtration
also stays in it and retains every numerical tie-breaker.


Among these families take a minimal polygon and then
lexicographically minimal cumulative second characters at its breaks.
The choices exist by the integral total degree 16 with bounded ranks,
the upper bounds just proved and the fixed sum of characters.
No further zero-normal change at these cuts is possible. If the polygon
stays equal, each new prefix up to the cut injects into its old counterpart
by projection and slope vanishing. Its quotient has finite length by
equality of degrees. At the cut the length is positive by nonsplitting,
contradicting minimality. Thus at every such cut there exists an actual
extension on $X$ inducing a nonzero normal map. Consecutive gaps are
at most four by slope vanishing, and at a gap of four the map factors
from the last prefix factor to the first suffix factor twisted by $N$.

The slope-zero term $H$, if present, has trivial double dual. Project
to as many generically independent coordinates as its rank. The
determinant on double duals has effective divisor of degree zero,
so is a nonzero constant in a trivialization and the projection is an
isomorphism on double duals. Thus $z_H=-\ell(H^{\vee\vee}/H)$.

## 3. Arithmetic and a line obstruction

Repeat each $s$ by multiplicity $m$. The resulting eight entries sum to
16 and have second moment at least $12b\ge96$. To enumerate, with
remaining rank $r$ and degree $e$ choose $1\le m\le r$ and
$0\le l\le\lfloor em/r\rfloor$, set $s=l/m$ and require strict
increase with gap at most four between groups. Recurse on $(r-m,e-l)$.
For the degree pairs enumerate $u+v=l$ with
$(u-v)^2\le m(\sum m_js_j^2-96)$, requiring $(0,0)$ at slope zero.
Subtract $m s^2-4\lfloor uv/m\rfloor$ from the available excess
at each step. Require $b\ge8$ and $\sum\lfloor uv/m\rfloor\ge3b$.
For adjacent rank-one factors at gap four require difference $(2,2)$,
since a nonzero normal map extends to their double duals with total
degree zero. This finite recursion gives the following table, checked
by the accompanying code. Pairs are in the negative convention.

| Last three entries | Preceding five entries | Possible degree data |
|---|---|---|
| $1,5,9$ | $0^{5-m},(1/m)^m$ for $1\le m\le5$ | last two $(3,2),(5,4)$ or exchanged, $b=8$ |
| $2,5,9$ | all zero | $(0,2),(3,2),(5,4)$ or exchanged, or $(1,1),(2,3),(4,5)$ |
| $2,6,8$ | all zero | $(1,1),(3,3),(4,4)$ |
| $3,5,8$ | all zero | $(1,2),(3,2),(4,4)$ or exchanged |
| $4,4,8$ | all zero | rank-two pair $(4,4)$ and last pair $(4,4)$ |

“Exchanged” means swapping the two coordinates of every indicated pair.
When $m=1$ the two entries of value one belong to one semistable block.

We use the following elementary obstruction. For a line $U$ on $D$ an
extension of $i_*U$ by $i_*U(-2,-2)$ with nonzero normal map is a line
bundle on the double quadric. Indeed the normal map is an isomorphism,
and a lift of a local generator freely generates over the doubled ring
by comparing the quotient and the layer multiplied by the equation.
Such a line can exist only if the two degrees of $U$ agree in $k$.
Taking logarithmic differentials of lifted transition functions shows
that the $d\log$ class on $D$ lies in the image of
$H^1(\Omega_X^1|_D)\to H^1(\Omega_D^1)$, since differentiation of
the squared equation vanishes on $D$. The restricted Euler sequence
gives a one-dimensional source generated by the hyperplane class.
Its image is the diagonal, whereas the two coordinates of the class
are the degrees in $k$, by the transitions on the two projective lines.

## 4. Eliminations before the four-step test

**Tail $1,5,9$.** Name the rulings so that the last two pairs are
$(3,2),(5,4)$, carrying $L$ along. Write $M$ for the prefix of rank six.
It has $c_1=(0,-2)$ and $\operatorname{ch}_2=-2+p_5+p_9$ where $p_i$
are the point lengths of the last factors. The normal map at the first
gap of four gives a nonzero $M\to I_5(-1,0)$. The image is
$I_Z(-1,0)$ with $Z$ finite, because it comes from the semistable
slope $-1$ block and a divisorial loss would decrease its slope.
Let $K$ be its kernel. Thus $c_1(K)=(1,-2)$ and
$\operatorname{ch}_2(K)=-2+p_5+p_9+\ell Z$. Its slopes are between
$-1$ and zero, by equal-slope semistability of the kernel on that last
block. $K(-1,1)$ has no sections, since the slope-zero term embeds in
a trivial bundle and the rest has negative slopes. It has no second
cohomology by duality. Hence
$$
 0\ge\chi(K(-1,1))=p_5+p_9+\ell Z .
$$
All three lengths vanish and $H^1(K(-1,1))=0$. This vanishing persists
when either twist increases. In fact for a general ruling line of class
$e=(1,0)$ or $(0,1)$ and the current twist $w$, $H^2(K(w-e))=0$
by slopes. The restriction sequence gives vanishing of first cohomology
on the line and then for $K(w+e)$, since $e$ restricts trivially there.
It follows that $H^1(M(3,2))=0$ using the quotient $\mathcal O(-1,0)$.
The value-five line splits off the prefix through five. Restrict the
last-cut extension to that line, with the original $L$ twist.
Its normal map is an isomorphism, impossible by the line obstruction,
since the degree difference is $2$ or $-4$.

**Tail $2,5,9$.** In the first two degree options the normal map at
the cut before five is impossible. The value-zero term cannot contribute
by slope and the source and target lines on double duals differ by three
in one coordinate before normal twist. In the last option all defects
vanish by equality of the character sum. The filtration on $D$ splits
by $H^1$ vanishing for the nonnegative differences of pairs. Restriction
at the last cut gives degree difference four for $L(-2,-3)$, excluded.

**Tail $4,4,8$.** All character bounds are equalities. The rank-two
factor twisted by $(2,2)$ is semistable with $c_1=0$ and second character
zero. It has at least two sections by Riemann-Roch and duality.
A nonzero section has no divisor of zeros by semistability, and its
saturation is a copy of the trivial line by taking the double dual.
The remaining torsion-free rank-one quotient is trivial by its character.
The extension splits by $H^1(\mathcal O_D)=0$. Thus the entire
filtration splits on $D$, and restriction of the last cut to one of the
two lines carrying a nonzero normal map contradicts degree difference three.

## 5. A chain criterion in arbitrary width

We give a way to force a whole chain using the enlarged extremal
choice. The criterion works without the small-rank enumeration. In
sections 1, 2 and 2a replace 16 as width by any even $t$, 48 by $3t$,
32 by $2t$, 64 by $4t$ and 8 as half-width by $t/2$.
The same proofs, independent of characteristic up to this point in
sections 1 and 2, give $a+b=t$, $b\ge t/2$, $z=3b$ and an attainable
extremal filtration if the rank is $3t$.

Suppose the split extremal factors after twisting consist of a top
block of point ideals times $A$ (including empty schemes) and then
rank-one factors
$$
 F_i=i_*(I_i L(-u_i,-v_i)),\qquad 1\le i<n,
$$
one per strictly lower HN slope. Here point ideals can have arbitrary
finite colength. Set $u_0=v_0=0$. Require each lower factor to have
no sections for degree reasons, meaning $v_i>0$ or $u_i>3$. Suppose
also that whenever $j\ge i+2$, at least one of $u_j-u_i,v_j-v_i$
exceeds two.

**Chain criterion.** After specializing the point schemes there must be
an attainable direct sum of the unused top summands with a single
equivariant chain, from one top summand through all the lower factors
in order. All consecutive normal maps are nonzero. The group is the
product $G$ of the two affine groups on $x,y$, acting projectively on
$X$. In particular the supports of all the finite schemes can be taken
to be $P$. The numerical test below then applies in every characteristic.


First specialize the ideal schemes simultaneously in their projective
Hilbert schemes, using the Borel fixed point theorem in the orbit
closure for this connected solvable group. Section 2a preserves
attainability. Connectedness and the unique fixed point force every
finite support to be at $P$.

We give details of two rules used in forming the extensions.

* A nonsplit two-factor extension on $D$ of a higher slope factor
  by a lower one is impossible if its direct sum with the untouched
  factors is attainable. We allow a summand of the slope-zero term
  as the higher factor. The polygon can only drop. If unchanged, at
  the higher slope break the new higher part projects into the old
  one with finite cokernel. This follows by the intersection argument
  of section 2 applied to the two factors, with the other summands
  unchanged. More explicitly their direct sum contributes the same
  multiset of slopes on both sides, so equality requires the same
  two slopes for the modified pair. The injection at the higher slope
  cannot be an isomorphism by nonsplitting. Thus the cumulative character
  drops there. The zero piece still embeds into a trivial bundle.
  This contradicts extremality. We can isolate such a pair by taking
  any associated graded on $X$, including splitting a subobject or
  quotient from the rest and then splitting the remaining factors.
* For equivariant source $S$ and target $T$, the nonempty set in
  $\mathbf P\operatorname{Ext}^1_X(S,T)$ of attainable middle terms
  with fixed additional equivariant summands is closed and $G$-stable.
  Indeed on each affine chart take the family of linear combinations
  of a basis of extensions by direct sums, pullbacks and pushouts.
  This is flat as an extension of constant flat families. Section 2a
  applied to the dense subset in each component of the closure proves
  closedness. Thus there is a fixed line by Borel's theorem. Its
  representative admits an equivariant structure after adjusting
  the endpoint character when $\operatorname{Hom}(S,T)=0$, which
  holds below by slopes, with one equal-slope exception checked in section 9. To see this,
  the rational action on the extension line is a character. Remove
  it by twisting a linearization. On $G\times X$ the pulled back
  extension and the constant one with endpoints identified have the
  same class, by flat base change of Ext over the affine group
  (use a locally free resolution on $X$ and affine Čech cochains).
  The isomorphism fixing endpoints is unique by Hom vanishing, hence
  satisfies the cocycle law. This argument also explains algebraicity
  of the Ext representation. Any nonzero equivariant normal map
  between the rank-one ideals extends to a section on double duals.
  On the finite chart it is a constant in the usual affine frames since
  translations have no nontrivial characters and act trivially on
  these frames. Equivalently a translation-stable polynomial line
  consists of constants, in any characteristic.

Start with the deepest factor as a chain $Y$. At each step suppose
$Y$ starts at $F_j$ and includes all deeper factors, and all unused
higher factors are split off. It has no sections. Modify at the
quotient $Y$ and isolate any nonzero incoming component from a single
higher summand $S$ by taking the preimage of $S$ and splitting off
the other summands. Project the class to the top $F_j$ of $Y$. If
zero, exactness gives an extension by the remaining subchain pushing
out to this class. In the middle term this smaller extension occurs
as a subobject with quotient $F_j$, by the pushout presentation.
Continue until reaching a nonzero projection to some $F_l$. Such a
projection exists since the starting class was nonzero. Its two-step
middle term can be isolated in a graded object, first splitting off
all skipped quotients, then the factors below $F_l$.

Thus that projection must have nonzero normal by the first rule.
On double duals the normal section has bidegrees
$(2+u_i-u_l,2+v_i-v_l)$ where $S$ is at index $i$. The no-skipping
condition forces $l=j=i+1$. In particular the full chain was preserved.
The fixed-line rule now gives an equivariant extension with the same
nonvanishing since the argument applies to every eligible nonsplit
class. Induct to the top. This proves the criterion.

## 6. Chart obstruction and the tail $3,5,8$

For the general chain define
$$
 X_a=\{i:a\le 3-u_i+i\},\qquad Y_b=\{i:b\le i-v_i\}.
$$
Within $k[s]/s^n$ take the intersection of the span of $s^i$ for
$i\in X_a$ with $(1-s)^{b-a}$ times the span of $s^i$ for
$i\in Y_b$. Let $R_{ab}$ be the set of possible initial orders of
its nonzero elements. For each index the point length must satisfy
$$
 \ell(\mathcal O_D/I_i)\ \ge\
 \#\{(a,b): i\in X_a\cap Y_b,\ i\notin R_{ab}\}.                 \tag{*}
$$
At index zero use the selected top ideal. This test is finite because
if either set is full no common index is lost, and if either is empty
there are no common indices. Section 10 gives the overlap calculation
for general $n$ (replace $u_i$ by $v_i$ on the upper right chart).
Here the same overlap formulas use $w^n=0$, since the successive
normal sections are nonzero constants on the finite chart. Each
absent initial order is a missing monomial in the corresponding
rank-one ideal on the last chart. Indeed the graded frame at $P$ has
weight $(3-u_i+i,-v_i+i)$, and each affine coordinate decreases the
corresponding weight by one. Every graded monomial in the ideal lifts
equivariantly in the corresponding filtration subobject by affineness.
This proves $(*)$ including for nonsaturated point conditions.

For the tail $3,5,8$ all defects are zero by the character sum.
The ordered bidegrees with the selected top are
$$
 (0,0),(1,2),(3,2),(4,4)\qquad\text{or}\qquad
 (0,0),(2,1),(2,3),(4,4).
$$
They meet the criterion, so we have an equivariant chain. We spell
out the top-weight test.

### Four affine charts

On the chart of $X$ with first matrix entry one, write the matrix as
$$
 \begin{pmatrix}1&y\\x&xy+z\end{pmatrix}.
$$
The torus weights of $x,y,z$ are $(1,0),(0,1),(1,1)$.
Take the generator of the top quotient $A$ of weight zero on this
chart and lift equivariantly to $e$. Lifts of weight zero exist by
affineness and torus weight decomposition. Since all three normal
entries are nonzero constants, $e,ze,z^2e,z^3e$ are a basis over
$k[x,y]$ by passing down the filtration, and $z^4e=0$.
Normalize the graded frames accordingly. The $i$th graded line has
degrees $(3-u_i,-v_i)$ with indices $i=0,1,2,3$ as in the two lists.

On the chart with lower left entry normalized to one use
$1/x, y'=y+z/x$ as parameters along $D$. Its $i$th graded frame lifts
equivariantly and on the overlap must equal
$x^{3-u_i}z^i e$. Indeed this is the leading term by the line transition,
and any correction in $z^j e$ for $j>i$ would need negative $y$ degree
in $k[x^{\pm1},y]$. The lifted frames form a basis over $k[1/x,y']$
by their graded images. The upper right chart similarly has frames
$y^{-v_i} z^i e$ over $k[x+z/y,1/y]$.

On the last chart, where the lower right entry is normalized to one,
lift its top frame equivariantly. Its weight is $(3,0)$.
On the dense torus this lift has the form $x^3 P(w)e$ where
$w=z/(xy)$, $w^4=0$ and $P(0)=1$. On the overlap with the lower left
chart only $y'$ is inverted, so in the $i$th frame the required
coefficient is a scalar times $x^{u_i-i}(y')^{-i}$. This is regular
only for $u_i\le i$. On the upper right overlap the coefficient is
a scalar times $(x+z/y)^{3-i}y^{v_i-i}$, requiring $v_i\le i$.
Consequently with $s=w/(1+w)$,
$$
 P(w)\in\operatorname{span}\{s^i:u_i\le i\}
 \ \cap\ (1+w)^3\operatorname{span}\{s^i:v_i\le i\}.
$$
Multiplying through by $(1-s)^3$ gives two spans in $k[s]/s^4$.
The index sets are $\{0,1\},\{0,2\}$ or the reverse. The four
coefficient rows for $(1-s)^3 s^i$ from the first set and $s^j$ from
the second have determinants $8$ and $-8$ respectively. The intersection
is zero in characteristic different from two. This contradicts $P(0)=1$
and proves the four-step assertion.

## 7. The residual numerical data

The surviving factors at slopes $0,-2,-6,-8$ before twisting are
$H,I_B(-1,-1),I_C(-3,-3),I_J(-4,-4)$, with $H$ of colength $h$
in a trivial bundle of rank five. Put $p=\ell B,q=\ell C,d=\ell J$.
The character gives $h+p+q+d=2$. Take the split associated graded by
section 2a. The middle-cut normal must go from $I_B$ to $I_C$ after
twisting, hence is a scalar times inclusion by taking double duals.
So $p\ge q$. At $p=0$ this gives the impossible line extension of
section 3 with degrees $(2,-1)$.

Even $p=q=1$ is impossible. In the split model pull back the middle
extension to the second summand and push it out to the third. The
normal is an isomorphism of point ideals with the indicated twists.
An extension of $i_*U$ by $i_*U(-2,-2)$ with isomorphic normal,
for $U$ a line times a point ideal, is a module $M$ on $2D$ reducing
to $U$ with zero positive Tor against $D$. Indeed the periodic
resolution with differential the quadric equation computes these Tors,
and its kernel and image on $M$ coincide by the normal isomorphism.
Surject a vector bundle onto $M$ on $2D$. Its kernel reduces to a
vector bundle since $U$ has projective dimension at most one on $D$.
The kernel itself is locally free by lifting bases and using the first
Tor vanishing for the kernel, followed by Nakayama. The determinant
of the resolution extends $\det U$, contradicting section 3.

The remaining triples $(h,p,d)$ are $(0,1,1),(0,2,0),(1,1,0)$.
We next exclude the first two, then force a fifth step in the last.

## 8. Applying the criterion

The three remaining numerical cases have a split top as required. At colength one a constant basis change gives $H=L^{-1}\otimes
(L^4\oplus I_{P'}L)$ on $D$, since a quotient of length one is
evaluation followed by a linear functional. The lower bidegrees
are $(1,1),(3,3),(4,4)$. All lower factors are sectionless and
nonconsecutive bidegrees differ by at least three in both entries.
Section 5 now forces the chain. Write $S$ for its top and $Z$ for
the subchain of the bottom three factors.

## 9. A mandatory defect and a fifth layer

Suppose first $S=A$. The torus comparison in section 6 applies off
$P$ with $u_i=v_i$ equal to $0,1,3,4$ in that order. On the last
chart one can still lift the top frame of weight $(3,0)$ by affineness
and weight decomposition, because the top is free on $D$. Defects
in the lower factors do not affect either overlap. Both index sets
are $\{0,1\}$. The determinant of $1,s,(1-s)^3,s(1-s)^3$ modulo
$s^4$ is 6 up to sign, a contradiction. This excludes every isolated
component from a free $A$, and eliminates $(0,1,1)$ and $(0,2,0)$.
We are left with $h=p=1$, $q=d=0$, and $S=I A$. This proves the
claim on $A^4\oplus Z_4$ where $Z_4$ is the four-step chain just found.

Now the ratio of the linear to quadratic Hilbert coefficients of
$T_j$ is $5-2j$, unchanged by finite defects. Thus $Z_4$ has ratio
$1<3$. Section 2a permits another modification, at the quotient
$Z_4$ of $A^4\oplus Z_4$. Isolate a nonzero component from a copy
of $A$. Its projection to $I A$ cannot be zero. Otherwise the
subextension by $Z$ would give an attainable four-step chain with top $A$
and with the other summands split off, excluded in section 9's
first paragraph by the same component and fixed-line rules of section 5. The projected
class cannot have zero normal either, since
$\operatorname{Ext}^1_D(L,I_P L)=H^1(I_P)=0$. Thus the fixed-line
rule applies again with nonzero normal. In this equal-slope step
$\operatorname{Hom}(A,Z_4)=0$ because the lower slopes are strictly
smaller and $\operatorname{Hom}(A,I A)=H^0(I_P)=0$. This proves the claim on
$A^3\oplus Z_5$. Here the cut uses the generic linear presentation,
since the four-step quotient has sections.

## 10. Identification and failure of generation

For $n=4,5$ put $m=n-4$, and let $u_i=v_i$ be $m$ additional initial
zeros followed by $0,1,3,4$. The ideals are at indices $m,m+1$.
Use the finite chart and the two side charts of section 6, with
$z^n=0$, $e$ of weight zero and frames
$$
 z^i e,\qquad x^{3-u_i}z^i e,\qquad y^{-u_i}z^i e,
 \qquad 0\le i<n
$$
respectively. These are forced by equivariance as in section 6, since
all consecutive normals are nonzero constants there. For uniqueness
across $P$ take the intersection of the two side modules on the last
chart in their common localization. In the last chart the two
coordinates on $D$ lift to $y/(xy+z),x/(xy+z)$. Use the order in $z$
on the dense torus for the filtration. In weight $(a,b)$ write a
section as $x^a y^b P(w)e$, $w=z/(xy)$, $s=w/(1+w)$. The allowed
polynomials modulo $s^n$ are exactly
$$
 (1+w)^b\operatorname{span}\{s^i:a\le 3-u_i+i\}
 \ \cap\
 (1+w)^a\operatorname{span}\{s^i:b\le i-u_i\}.
$$
Indeed the lower left coefficients are scalar multiples of
$x^{a-3+u_i-i}(y+z/x)^{b-i}$, and the upper right ones of
$(x+z/y)^{a-i}y^{b+u_i-i}$. This gives both necessity and sufficiency.

The threshold $i-u_i$ is $m$ at indices $m,m+1$ and $m-1$ everywhere
else. Thus outside $a\le 3+m,b\le m$ there is nothing, and strictly
inside all orders are present. On just one boundary the two indicated
orders survive. At the corner $(3+m,m)$ cancel the common power $s^m$
and a unit, giving the same determinant 6 modulo $s^4$ as above. Thus
the intersection loses just the constant frame monomials in those
two graded lines, yielding the prescribed point ideals. The actual
sheaf injects into this intersection by purity, and the filtration
is the order filtration since all graded pieces are torsion-free
on $D$. Its leading coefficients already give those same ideals by
the line transitions. Equality follows by induction on the filtration.
This proves uniqueness without assuming a priori local freeness.

On the first chart the global sections of weight $(a,b)$ are polynomials
in $w$ of degree at most $\min(a,b)$ in the above notation, with
$a,b\ge0$, also satisfying the intersection conditions. In particular
$b\le m$. At the point $1/x=y+z/x=0$ on the lower left chart on $D$,
the frame at index $m+1$ survives modulo the maximal ideal: the transverse
operator $-z/x^2$ advances the index with coefficient
$-x^{u_{i+1}-u_i-2}$, vanishing there for the step from $m$ to $m+1$.
This surviving vector has second weight $m+1$, impossible for an
evaluation of global sections. This proves failure of generation.
There is at least one global section, namely $e$ by the same chart
test, justifying the comment about the fifth cut.

## 11. Two surviving obstruction classes

By duality on $X$ and the Cartier resolution of $4D$,
$$
 H^2(Z_4(-1))^* = \operatorname{Ext}^1_X(Z_4,\mathcal O_X(-3))
 = \operatorname{Hom}_{4D}(Z_4,\mathcal O_{4D}(5)).
$$
The second equality follows also from change of rings, as the derived
dual of the Cartier structure sheaf into $\mathcal O_X(-3)$ has only
degree-one cohomology $\mathcal O_{4D}(5)$.
Two independent maps send $e$ to $1,y$ on the finite chart. To check
the lower left chart, the images in its frame for the target are
$x^{-2-u_i} z^i y^b$, $b=0,1$. Substitute $z=x^2(z/x^2)$ and
$y=(y+z/x)-z/x$. The exponents of $x$ are at most
$-2-u_i+2i+1\le0$ for $i<3$, and for $i=3$ the correction term
vanishes so the bound is $-2-u_3+6=0$. On the upper right chart
the exponents of $y$ are $b-u_i+2i-5\le0$. The target on $4D$
has depth two at $P$ as a hypersurface line bundle, so the maps
extend uniquely by extension of sections across that point (apply to
images of generators and their relations). Independence holds already
on the first chart.

There are no further maps. Decompose into torus weights and write
a nonzero image on the first chart with lowest term $x^a y^b z^i$,
where $a,b\ge0$. This chart detects maps by purity of the target.
Test on the lower left frames of indices $0\le j\le3-i$.
The coefficient of transverse order $i+j$ requires
$$
 a\le \min_{0\le j\le3-i}(2+u_j-2j)-2i .
$$
For $i=0,1,2,3$ these bounds are $0,-1,-3,-4$. Thus $i=a=0$
and a higher correction of the same weight would require a negative
$x$ exponent. The upper right frame at $j=3$ gives $b\le3$.
For $b=2,3$ the lower left frame at $j=1$ has a pole in transverse
order three, with coefficient $\binom b2$ times a unit at the
generic point of $1/x=0$. These coefficients are nonzero in the
stated characteristics. This proves equality.

Finally $A(-1)=i_*\mathcal O_D(2,-1)$ is acyclic by the product formula.
So is any successive extension of copies of it. The cohomology exact
sequence proves the asserted persistence for extensions with $Z_4$
at the bottom, including those with $Z_5$ there. In fact any
filtration with one $Z_4$ and four $A$ factors in any order has the
same cohomology after this twist. The zeroth group vanishes by
the four graded lines of $Z_4$ and the first has dimension two by
the zero Euler characteristic. A flat specialization
can gain cohomology. Neither this calculation nor the failure of
generation of a special fiber establishes failure for its generic fiber.

## Context and verification

[Landsberg and Ryder, section 3](https://arxiv.org/abs/1509.08323)
give the benchmark $3t$ and $3t+\lceil t/7\rceil$ and discuss the
prospect of $3t+1$.
[Conner, Harper and Landsberg](https://arxiv.org/abs/1911.07981)
give the width-three theorem by border apolarity.
[Denker et al., Appendix G](https://arxiv.org/html/2608.23399v1#A7)
report numerical overlap experiments through width four.
Additional methods checked include
[border cactus apolarity](https://arxiv.org/abs/2601.19558),
[Kronecker-Koszul flattenings](https://arxiv.org/abs/2602.12762)
and [beyond weak border apolarity](https://arxiv.org/abs/2609.12121).
No priority claim is based on this search.

Run `python3 -IB verify.py` here. The program uses standard-library
integer and rational arithmetic. It checks the exterior minors, polynomial
identities, full slope and degree enumeration, defects, line cohomology,
chart determinants, weights, obstructions and twist exponents. The
geometric steps are proofs on paper, not consequences of the program.
