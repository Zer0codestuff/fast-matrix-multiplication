# A four-step extension obstruction at width sixteen

## Result and scope

Let $k$ be algebraically closed of characteristic zero or greater than three.
Let $M_t$ denote $\langle 2,2,t\rangle$ and let $\underline R$ denote
geometric border rank, defined using Zariski closure of sums of simple tensors.
The following **necessary condition** leaves $\underline R(M_{16})=48$
open.

**Reduction theorem.** If $\underline R(M_{16})\le48$, there is a flat family
on $X=\mathbf P^3$ over a complete discrete valuation ring with globally
generated generic fiber. Its special fiber is $i_*(L\otimes E)$ on the
Segre quadric $i:D=\mathbf P^1\times\mathbf P^1\hookrightarrow X$,
where $L=\mathcal O_D(3,0)$. For slope with respect to $(1,1)$, the successive
Harder-Narasimhan factors of $E$ must, for the extremal choice below, be

$$
 H,\quad I_B(-1,-1),\quad I_C(-3,-3),\quad I_J(-4,-4).
$$

Here $H\subset\mathcal O_D^5$ has finite colength $h$, and $I_B,I_C,I_J$
are ideals of finite schemes, of lengths $p,q,d$ respectively. Necessarily
$B\supseteq C$ and
$$
 (h,p,q,d)\in\{(0,1,0,1),(0,1,1,0),(0,2,0,0),(1,1,0,0)\}.
$$
In particular the extremal filtration cannot consist of bundles.

**Four-step obstruction.** Write $T(u,v)=i_*L(-u,-v)$. For either list
$$
 (0,0),(1,2),(3,2),(4,4)\qquad\text{or}\qquad
 (0,0),(2,1),(2,3),(4,4)
$$
there is no filtered sheaf on $X$ with these four $T$'s in order
**from quotient to subobject** and all three consecutive normal maps
nonzero. This assertion alone holds in every characteristic other than two.
The obstruction is a determinant of absolute value eight. It uses the
three normal maps simultaneously.

The starting construction and slope optimization follow the supplied local
notes on short rectangles, width eight and the slope obstruction. We include
their arguments here. The width-sixteen elimination and the four-step test
and its sharpness example in section 8 are the additional results. We use standard general facts on coherent
sheaves, including the Quot scheme, surface Riemann-Roch, duality and
Harder-Narasimhan filtrations. No numerical experiment about tensor
decompositions is an input.

## 1. Exterior map and paired families

Take $U,V$ of dimension two, $W$ of dimension $t=16$,
$X=\mathbf P(U\otimes V)$ parametrizing lines, $Q$ its universal quotient,
$P=\Lambda^2 Q=Q^\vee(1)$ up to a constant line. The tensor in question is
$\sum_{ij\alpha}u_iv_j\otimes(v^j w^\alpha)\otimes(u^i w_\alpha)$
in paired bases. Project the first factor to $Q$ and wedge. This gives
$$
 K_0:G=V\otimes W\otimes Q\to F=U^\vee\otimes W\otimes P,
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

Among families reached this way take a minimal polygon and then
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

## 5. From the tail $3,5,8$ to one filtered sheaf

All point lengths vanish and the filtration on $D$ splits by nonnegative
coordinate differences. Denote the four successive lines of the four-step
obstruction by $A,B,C,J$ in the order written, including $L$ and pushforward.
The family thus has special fiber $A^5\oplus B\oplus C\oplus J$.
The last three have no sections. For every nonconsecutive pair in
this order the forward $\operatorname{Ext}^1_X$ vanishes by the line
calculation in section 2. For the consecutive pairs the dimensions
of the kernel of the normal map are $0,1,0$, and normal spaces have
dimensions $2,3,2$, with surjectivity since the consecutive $H^2$ vanish.

Apply section 2 to the quotient $J$. Only the $C$ component of the
extension can be nonzero. We obtain $A^5\oplus B\oplus Y$ where
$0\to J\to Y\to C\to0$ has nonzero normal map.
Now use the sectionless quotient $Y$. By the same vanishings
$\operatorname{Ext}^1_X(A,Y)=0$ and
$\operatorname{Ext}^1_X(B,Y)\to\operatorname{Ext}^1_X(B,C)$ is
injective. We obtain $A^5\oplus Z$ with
$0\to Y\to Z\to B\to0$ whose pushout by $Y\to C$ is nonsplit.
If that pushout has zero normal map, it is the unique nonsplit
extension on $D$ up to scalar, with middle term $T(2,2)^2$ by pulling
back the Euler sequence on the ruling with difference two.
Then $Z$ is an extension of $T(2,2)^2$ by $J$. Each such extension
splits by the degree-three line obstruction and $H^1(-2,-2)=0$.
This contradicts the nonsplitting of $Y$ by restriction to $C$.

Finally use the sectionless quotient $Z$. Since
$\operatorname{Ext}^1_X(A,Y)=0$, some copy of $A$ gives a nonzero
class after projection to $B$. Pull back along that copy. This constructs
precisely a four-step sheaf with all three normal maps nonzero.
The argument uses the whole filtered extension, since a map between
two graded factors by itself would not imply this conclusion.

## 6. Proof of the four-step obstruction

### Specializing the adjacent classes

For fixed consecutive extension classes, existence of a four-step
object is a Zariski closed condition here. We give details to control
the specialization. Take injective resolutions of the four lines on
$X$, and use the complexes of maps between the resolutions, with
differential $\partial$ and composition. Write $a,b,c$ for consecutive
degree-one cocycles, chosen linearly in the classes. The required
conditions are
$$
 \partial u=-ba,\qquad \partial v=-cb,\qquad
 \partial w=-(cu+va)
$$
with $u,v,w$ of degree one in the two length-two and the length-three
positions respectively. These are the entries of the square of the
differential on the triangular direct sum. Conversely such a differential
gives the sheaf by degree-zero cohomology, since each graded piece
has cohomology only in degree zero. Any filtered sheaf supplies such
a complex by the injective horseshoe construction along the filtration.
Changing consecutive representatives by coboundaries is triangular
conjugation with identity diagonal.

The first two conditions require vanishing of two cohomology products.
Use linear splittings on the spaces of boundaries, extended linearly
to the ambient cochains, to choose $u,v$ bilinearly. The last right
side is a cocycle on that zero locus. Its class is independent of the
choices since the two skipped $\operatorname{Ext}^1$ groups vanish,
so changes are boundaries after composition with cocycles. Vanishing
of this last class is a trilinear condition there. This proves closedness,
also in the product of projective spaces of adjacent classes because
the conditions are multihomogeneous.

The two diagonal tori act by scaling affine coordinates $x,y$ of $D$.
The outer normal spaces consist of linear forms on one ruling and the
middle one consists of quadratics on the other. The extra one-dimensional
kernel in the middle contributes the middle weight under simultaneous
scaling. Indeed the determinant-one diagonal subgroups give weights
$-2,0,2$ on the quadratics and zero on $H^1(\mathbf P^1,\mathcal O(-2))$,
up to the same character shift. These actions lift to $X$ by the Segre
coordinates. Choose the origins so the three nonzero normal sections
are nonvanishing there. Under pullback by simultaneous scaling towards
the origin and projective normalization, the three limits are the
constant monomials in the affine chart, with no kernel component.
Closedness therefore supplies a sheaf with these adjacent classes.

We can take this sheaf equivariant under the full two-dimensional torus.
Choose the four linearizations successively to make all three adjacent
classes invariant. Build the first two factors from the bottom and
then extend upwards. At each step the lift of the prescribed adjacent
class to an extension by the remaining filtered object is unique as an
extension class by the skipped $\operatorname{Ext}^1$ vanishings.
Thus it is invariant. For clarity, an invariant class of extensions
of equivariant coherent sheaves has an equivariant representative here.
Resolve the source by finite sums of linearized negative twists using
equivariant evaluation of sufficiently large twists at each step.
For the first surjection choose the twist large enough that its source
has zero first Ext into the target by Serre vanishing. Extension classes
are then a quotient of Hom from the kernel into the target. Weight
decomposition lifts an invariant class to an invariant homomorphism,
and pushout gives the equivariant extension.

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

## 7. The remaining tail

For $2,6,8$ the table and Chern sum yield precisely the factors in the
reduction theorem and $h+p+q+d=2$. The middle gap forces a nonzero
map $I_B\to I_C$ after the indicated twists, hence $I_B\subseteq I_C$
by extension to double duals. If $p=0$, then $q=0$. The prefix through
two splits because $H^1(H(1,1))=0$. Indeed global sections of $\mathcal O_D(1,1)^5$ surject
onto the corresponding quotient of length at most two. Its annihilator defines a scheme of length at most
two, since at a double point such a module is cyclic or killed by the
maximal ideal. The Segre embedding separates all schemes of length two.
Restrict the middle-cut extension to the value-two line and project
to the value-six line. The induced normal map is an isomorphism,
impossible for degrees $(2,-1)$. This leaves exactly the four
numerical distributions stated above.

The obstruction on a double quadric cannot simply be applied to an
inclusion of unequal point ideals. Even equal ideals on graded factors
do not by themselves supply a two-factor extension with that normal
map. No argument here excludes all four remaining distributions or
constructs a tensor degeneration from one. The reduction does not
improve the unconditional bound of 48, settle width eight, or give any
new ordinary-rank bound.

## 8. Sharpness of the four-step test

There is a filtered sheaf realizing all three nonzero normal maps for
the surviving distribution $(1,1,0,0)$, after removing four trivial
width labels. This also shows that the existence of the individual
nonzero normal extensions used in the slope argument is consistent
with the residual numerical data. We give the construction to distinguish
this obstruction from the stronger flat-family requirement.

Take the new list $(u_i,v_i)=(0,0),(1,1),(3,3),(4,4)$ and let
$P_\infty=(\infty,\infty)\in D$. Use the coordinates in section 6.
On the first chart take the cyclic module $k[x,y,z]/(z^4)$ with generator
$e$, filtered by powers of $z$. On the lower left chart take the free
$k[1/x,y']$-module with basis $x^{3-u_i}z^i e$ inside the localization
of the first chart at $x$. This is a module over the chart ring, since
multiplication by the transverse coordinate $-z/x^2$ advances the
index with coefficient $-x^{u_{i+1}-u_i-2}$, a polynomial in $1/x$,
and kills index three. On the upper right chart use the free module
with basis $y^{-v_i} z^i e$ over $k[x+z/y,1/y]$, the corresponding
coefficient being $-y^{v_{i+1}-v_i-2}$. These bases give isomorphisms
on the requisite overlaps by the filtration. In the intersection of
the two side charts the first matrix entry is invertible on the support,
since the reduced matrix has rank one with both off-diagonal entries
nonzero. Thus these prescriptions glue off $P_\infty$.

On the last chart the two coordinates on the reduced quadric lift to
$X'=y/(xy+z)$ and $Y'=x/(xy+z)$. Extend across the missing point by
intersection of the modules on $X'\ne0$ and $Y'\ne0$ inside their common
localization. This intersection is a module for the last chart ring.
It restricts back to the original modules, since a section on one open
belongs to the other after multiplication by a sufficiently high power
of the coordinate inverted on the first. Filter by requiring order at
least $i$ in $z$ on the dense torus. We now check coherence and identify
the graded factors.

In weight $(a,b)\in\mathbf Z^2$ write a section as $x^a y^b P(w)e$.
Repeating the frame comparison, the allowable $P$ form the intersection
$$
 (1+w)^b\operatorname{span}\{s^i:a\le 3-u_i+i\}
 \ \cap\ (1+w)^a\operatorname{span}\{s^i:b\le -v_i+i\}.
$$
Indeed the lower left coefficient must be a scalar times
$x^{a-3+u_i-i}(y')^{b-i}$ and the upper right coefficient a scalar
times $(x+z/y)^{a-i}y^{b+v_i-i}$. Both are also sufficient.
The two threshold lists are $(3,3,2,2)$ and $(0,0,-1,-1)$.
For $a>3$ or $b>0$ the intersection is zero. For $a\le2,b\le-1$
it is all four dimensions. When only one of $a=3,b=0$ holds in
the allowed region the intersection is a unit multiple of
$\operatorname{span}(1,s)$, with leading orders zero and one.
At $(3,0)$ the two spans after clearing the unit have coefficient
rows of $1,s,(1-s)^3,s(1-s)^3$ modulo $s^4$, of determinant six
up to sign. Thus this weight is missing entirely for the stated
characteristics.

In graded index $i$ the full line on this chart would have one monomial
for each weight $a\le3-u_i+i,b\le-v_i+i$, since $X',Y'$ lower the
respective weights by one. The calculation removes exactly the constant
frame monomial from indices zero and one, and nothing else.
Equivalently the leading coefficient map on the dense torus identifies
these graded modules with the corresponding ideals in their line frames.
In particular they are finite modules, so the four-step extension is
coherent. Its successive factors from quotient to subobject are
$$
 i_*(I_{P_\infty}L),\quad i_*(I_{P_\infty}L(-1,-1)),
 \quad T(3,3),\quad T(4,4).
$$
All three normal maps are nonzero already on the cyclic chart.
Adding $A^4$ to the first factor gives the announced ranks.
For the direct sum of these graded factors, an extension at each cut
is obtained by using its adjacent two-step subquotient and splitting
off the remaining factors. In particular all these cut tests hold
simultaneously for the same graded data.

This construction gives neither a flat family with globally generated
generic fiber nor a decomposition of $M_{16}$. It pinpoints why the
line argument cannot be continued just by requiring a simultaneous
chain of nonzero normal maps for the remaining profile.

## Reproduction and references

Run `python3 -B verify.py` in this directory. The standard-library program
checks the exterior minors, polynomial comparisons, exhaustive slope and
degree recursion, numerical defect list, line cohomology dimensions and
the four-chart determinants and the residual example over the integers. The sheaf and deformation
steps above are mathematical proofs, outside the scope of the computation.

[Landsberg and Ryder, section 3](https://arxiv.org/pdf/1509.08323#page=3)
give the rectangular benchmark $3t\le\underline R(M_t)\le3t+\lceil t/7\rceil$
over the complex numbers. This gives $[48,51]$ at width sixteen.
The local slope argument reaches $3t+1$ through width fifteen
outside characteristic three. Here the next width is reduced to a
single slope list.
For lower bounds in related formats see [Conner, Harper and Landsberg](https://arxiv.org/abs/1911.07981)
and [Landsberg and Michałek](https://arxiv.org/abs/1608.07486).
The paired-family and minimal-polygon inputs follow the repository
notes [short rectangles](../short-rectangular-all-fields/README.md),
[width eight](../rectangular-width-eight-lower/README.md)
and [slope obstruction](../rectangular-slope-obstruction/README.md).
