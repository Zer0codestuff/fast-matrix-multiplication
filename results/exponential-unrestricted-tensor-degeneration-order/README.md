# Exponential order is necessary for unrestricted tensor degenerations, even with a line as the approximating curve

## Theorem

For every integer $m\ge1$ there are explicit, same-format binary three-tensors $S_m,B_m$ of side $N_m=\Theta(m)$, independent of the field, with the following simultaneous properties.

* Both are multiplication tensors of explicit unital associative split-basic algebras with radical cube zero. Both are concise over every field, with only $O(N_m)$ nonzero entries, and they differ in exactly one entry. In particular their ordinary tensor ranks are $O(N_m)$.
* The literal polynomial curve $B_m+tE_m$, where $E_m$ is one coordinate tensor, is in the invertible local orbit of $S_m$ for every nonzero $t$ (over any field containing $t$). Its degree is one, and $B_m$ itself is not in that orbit. This is a genuine tensor degeneration.
* For **any** field $F$, integer $h\ge1$, and arbitrary square matrices $P,Q,R$ with entries in $F[[t]]$, if
  $$
  R\, S_m(Px,Qy)=t^q\big(B_m(x,y)+O(t^h)\big)
  $$
  as a bilinear map, with integer $q\ge0$, then
  $$q\ \ge\ \frac{h\,2^m}{48}.$$
  Here $S_m(Px,Qy)$ denotes the multilinear action by independent maps on both input factors and $R$ on the output; transpose conventions in tensor notation do not matter. The inequality includes arbitrary polynomial local maps, not just diagonal or monomial maps, regardless of their coefficients or degrees. A diagonal construction attains $q=O(h2^m)$. Thus the minimum unrestricted polynomial-degeneration order is $2^{\Theta(N_m)}$ already at $h=1$, despite the degree-one approximating tensor curve. Any polynomial witnesses must have an entry degree at least $q/3$ by the degree of the product. More generally, if $P,Q,R$ are arbitrary Laurent-series matrices and the output is $B_m+O(t^h)$, the scale-invariant budget $-\min v(P)-\min v(Q)-\min v(R)$ has the same exponential lower bound.

This proves a worst-case exponential obstruction to replacing arbitrary fixed-source tensor degenerations by polynomial-order local maps, and an exponential separation between the degree of an approximating curve in a fixed tensor orbit and the order of its local-map witnesses. It does **not** assert an exponential order lower bound for degeneration from a unit tensor (the general border-rank approximation-order problem), nor a new tensor-rank or ordinary matrix multiplication exponent. There are no catalysts or additional source copies in this fixed-source statement.

The new mechanism is an integer period-doubling cocycle in a three-layer directed Peirce algebra, with a rigid support graph. A quantitative near-unit normalization followed by idempotent lifting shows that even completely arbitrary local linear maps must obey the same cocycle valuation obstruction. Only the upper witness is diagonal.

## 1. The combinatorial period-doubling complex

All cochains in this section are **integer** antisymmetric values on oriented edges, and their period on an oriented closed walk is the signed sum of edge values. The equations for a triangular face are that the period on its boundary is zero. These equations will later apply to valuations in $\mathbb Z$, including when the coefficient field has characteristic two.

For $i=0,\ldots,m$ introduce disjoint oriented three-cycles $C_i=(v_{i,0},v_{i,1},v_{i,2},v_{i,0})$. They are not yet filled. For every $i<m$ introduce an auxiliary oriented six-cycle $D_i=(u_{i,0},\ldots,u_{i,5},u_{i,0})$. We attach two simplicial mapping cylinders with these six domain vertices. The first uses $u_{i,j}\mapsto v_{i,j\bmod3}$ (degree two); the second uses $u_{i,j}\mapsto v_{i+1,\lfloor j/2\rfloor}$ (degree one, some edges collapsed). In detail, for any of the two maps write $a_j$ for the image of $u_j$, with $j$ cyclic modulo six. If $a_j\ne a_{j+1}$, include the two triangular faces
$$\{u_j,u_{j+1},a_{j+1}\},\qquad \{u_j,a_j,a_{j+1}\}.$$
If $a_j=a_{j+1}$, include the single triangular face $\{u_j,u_{j+1},a_j\}$. Include all edges of these faces and of the cycles. All vertices on distinct levels and all auxiliary vertices are distinct, so these are ordinary simplicial complexes, not multisimplices. Let $K$ be their union.

For any zero-face-period cochain on $K$, write $d_j$ for its value along the domain edge $u_j\to u_{j+1}$, $c_j$ for the target edge $a_j\to a_{j+1}$ (zero if collapsed), and $\ell_j$ for the vertical edge $u_j\to a_j$. The two face equations (or the single collapsed-face equation) imply
$$d_j+\ell_{j+1}=\ell_j+c_j.$$
Indeed both sides are the period along the same diagonal of the quadrilateral; in the collapsed case that diagonal is just the vertical edge. Sum cyclically. The first cylinder gives $\operatorname{per}(D_i)=2\operatorname{per}(C_i)$, and the second gives $\operatorname{per}(D_i)=\operatorname{per}(C_{i+1})$. Thus
$$\operatorname{per}(C_m)=2^m\operatorname{per}(C_0). \tag{1}$$

There is such an integral cochain with $\operatorname{per}(C_0)=1$ and all edge values $O(2^m)$. On each $C_i$ put value $2^i$ on the oriented $0\to1$ edge and zero on the two others. On $D_i$ take the pullback of the first target cochain: $d_j$ is its target edge value. On the first cylinder put each $\ell_j=0$, with the diagonal value $d_j$. On the second cylinder the domain and target period are equal. Set $\ell_0=0$ and recursively $\ell_{j+1}=\ell_j+c_j-d_j$; the period equality makes the final $\ell_6=\ell_0$. Set diagonal values to $d_j+\ell_{j+1}$. These assignments agree on shared cycle edges, and every included face has zero period. All values are integral and upper bounded in absolute value by a fixed constant times $2^m$ since each cylinder has six domain edges. No field-dependent topological realization assumption is needed.

Now fill the triangle $F_0=\{v_{0,0},v_{0,1},v_{0,2}\}$ to obtain $L$, and take its barycentric subdivision. Its vertices correspond to the old nonempty simplices (dimension 0,1,2). There is an edge for every strict inclusion of such simplices and a triangular face for every chain of all three dimensions. Orient every edge from lower to higher dimension. This gives a tripartite oriented complex, all directed paths of length at most two.

Let $F_*$ be the one small triangular face
$$\{v_{0,0},\,\{v_{0,0},v_{0,1}\},\,F_0\}.$$
Delete just this face but keep **all** its edges and vertices; denote the remaining face set by $\mathcal B$ and the full face set by $\mathcal S$. Denote the common directed 1-skeleton by $G_0$. For any integer cochain on $G_0$ with zero periods on all $\mathcal B$ faces, the period of the subdivided old $C_0$ equals the directed period
$$h_* =w_{ab}+w_{bc}-w_{ac} \tag{2}$$
on the omitted face whose vertices are $a$ of dimension zero, $b$ of dimension one, $c$ of dimension two. This follows by summing the six oriented subdivision triangles of $F_0$; all internal radial edges cancel and five terms are zero. With the chosen $F_*$ on the oriented $v_{0,0}\to v_{0,1}$ half-edge, the sign in (2) is positive. For each old face of $K$, its six subdivision triangles are all retained and imply zero period on the subdivided old boundary. Apply the cylinder telescoping above to the signed sums along subdivided old edges. Hence for **every** such cochain,
$$\operatorname{per}(\widetilde C_m)=2^m h_*. \tag{3}$$
The last subdivided cycle $\widetilde C_m$ has exactly six oriented edges.

The integral cochain constructed on $K$ extends to this subdivided complex with (2) equal to one, and maximum absolute edge value $O(2^m)$. To see this explicitly, split each old edge into its two subdivided edges, giving the first half value zero and the second the old edge value (use any fixed orientation and antisymmetry). For each old triangular face, list its six boundary vertices $z_0,\ldots,z_5$ in oriented cyclic order; if its center is $f$, put $w(z_0,f)=0$ and recursively $w(z_{j+1},f)=w(z_j,f)-w(z_j,z_{j+1})$. For an old $K$ face the boundary period is zero so all six relations close. For $F_0$, start at the barycenter of edge $v_{0,0}v_{0,1}$ and go in the $C_0$ direction. The final boundary step is $v_{0,0}\to z_0$, and its small face is exactly $F_*$. Impose the first five relations, not the last. The last directed triangle then has period exactly the boundary period $1$. All other faces are zero, and each extension uses at most six edge values, so the upper magnitude remains $O(2^m)$. This establishes both the forcing identity and an actual witness.

The old complex has $9m+3$ vertices, $21m$ cylinder faces and $O(m)$ edges; filling $F_0$ and taking barycentric subdivision keep $O(m)$ counts. Since it contains the $m+1$ disjoint cycles, all relevant side sizes are $\Theta(m)$.

## 2. A rigid directed basic algebra with one-dimensional Peirce corners

We make every core vertex of $G_0$ intrinsically distinguishable using only linearly many auxiliary vertices. List the $V$ core vertices in some fixed order $v_0,\ldots,v_{V-1}$. Adjoin a directed anchor chain $z_0\to z_1\to\cdots\to z_{V+4}$ and one arrow $v_i\to z_{i+4}$ for each core vertex. No anchor points back to the core. Call the resulting graph $G$. Its number of vertices and arrows is $O(m)$.

The anchor chain is the unique longest directed path. A path entirely in the core has length at most two. A path beginning there and entering the chain at position $j\ge4$ has length at most $3+(V+4-j)$, strictly smaller than the full chain length $V+4$. Any path starting later on the chain is also shorter. Consequently every directed graph automorphism fixes the anchor chain termwise. Each core vertex has its unique arrow into one distinct anchor position, so it too is fixed. This is a purely adjacency rigidity argument; it does not depend on path products in the algebra.

Build a common vector space with basis $e_v$ for vertices of $G$, and $x_{ab}$ for its oriented edges $a\to b$. For each of the two face sets $\mathcal D=\mathcal S,\mathcal B$, define a multiplication by
$$e_u e_v=\mathbf1_{u=v}e_u,\qquad
e_u x_{ab}=\mathbf1_{u=a}x_{ab},\qquad
x_{ab}e_u=\mathbf1_{u=b}x_{ab},$$
$$x_{ab}x_{bc}=x_{ac}\quad\text{if }(a,b,c)\in\mathcal D,$$
and zero for every other product of two arrows. There are no face relations involving anchor arrows. This is an associative unital algebra: idempotents act as the matching endpoint labels, nonzero products of two arrows are length-two core faces of dimension orders $0,1,2$, and their result $x_{ac}$ has type $0\to2$ and cannot enter any further nonzero two-arrow product. Thus every triple of arrows associates to zero, and associativity with idempotents follows from the indicated endpoint tests. The identity is $e=\sum_v e_v$. The arrow span $J$ is the Jacobson radical (nilpotent with $J^3=0$, semisimple quotient $F^{|V(G)|}$). Every corner $e_aAe_b$ is one-dimensional if $a=b$ or $a\to b$ is an edge, zero otherwise; each $e_aAe_a=F e_a$ makes $e_a$ primitive.

Let $A_S,A_B$ be these two algebras and $S_m,B_m$ their multiplication tensors in the literal common basis. Their entries are binary; the only difference is $x_{ab}x_{bc}=x_{ac}$ for $F_*$. The dimension $N_m=|V(G)|+|E(G)|=\Theta(m)$. The number of nonzero entries is exactly $|V(G)|+2|E(G)|+|\mathcal D|=O(N_m)$. The unit ensures full input flattening ranks (multiplication by the unit is identity); the output flattening rank is full because every output is the product of itself and the unit. This holds over every field.

Take the cochain in Section 1 with missing directed face period one, extend by zero on the anchor arrows, and assign weight zero to the idempotents. Let $G(t)$ be the invertible diagonal map taking $x_{ab}$ to $t^{w_{ab}}x_{ab}$ and fixing $e_v$. The multiplication
$$G(t)^{-1}\,S_m(G(t)x,G(t)y)=B_m(x,y)+tE_m(x,y)\tag{4}$$
holds literally: a two-arrow coefficient has exponent $w_{ab}+w_{bc}-w_{ac}$, zero on $\mathcal B$ and one on $F_*$; the endpoint products are unchanged. For field values $t\ne0$ this is an isomorphism and an actual tensor orbit curve. Raise $t$ to its $h$th power to get precision $h$. Clearing the negative exponents from the two input maps and the output inverse produces integral diagonal polynomial maps and leading order $q=O(h2^m)$, since the maximum absolute cochain value is $O(2^m)$. This proves the claimed upper bound and the degree-one curve. We next show no arbitrary local-map witness can substantially reduce this order.

## 3. Quantitative near-unit reduction of arbitrary tensor degenerations

Work over $F$ arbitrary, with valuation ring $\mathcal R=F[[t]]$, field $K=F((t))$, valuation $v(t)=1$ and matrix valuation the minimum of entry valuations. Suppose $P,Q,R$ are arbitrary integral $N_m\times N_m$ matrices and
$$m_t(x,y)=t^{-q}R\, S_m(Px,Qy)=B_m(x,y)+O(t^h).\tag{5}$$
We will track both the isomorphism and its inverse. Each flattening of the unscaled right side is $t^q$ times a matrix with a unit full-row-rank minor, by the conciseness of $B_m$. In the corresponding flattening of the left side, the local factor ($P^\mathsf T$, $Q^\mathsf T$ or $R$ as appropriate) multiplies an integral matrix $M(t)$ with all other factors included. If $D(t)$ denotes the full-row-rank normalized flattening, choose a regular right inverse $H$ to $D(t)$ using its unit minor. Then $A M H=t^q I$ for the corresponding local factor $A$. It follows that all three maps are invertible over $K$ and
$$v(P^{-1}),v(Q^{-1}),v(R^{-1})\ge-q.\tag{6}$$
In particular for $C=t^{-q}R$, $v(C)\ge-q$ and $v(C^{-1})\ge0$.

Let $a=Pe$, $b=Qe$ in the source algebra $A_S\otimes K$. The physical maps
$$L_t(y)=m_t(e,y)=C(a\,Qy),\qquad
D_t(x)=m_t(x,e)=C(Px\,b)$$
are congruent to identity modulo $t^h$ and hence invertible over $\mathcal R$. Left multiplication by $a$ and right multiplication by $b$ are invertible over $K$; in a finite-dimensional unital algebra this makes $a,b$ units (a one-sided inverse, supplied by surjectivity, is a two-sided inverse by injectivity). Indeed $L_a^{-1}=Q L_t^{-1} C$ and $R_b^{-1}=P D_t^{-1}C$ in source coordinates. Applying these to $e$ and using (6) gives
$$v(a^{-1}),v(b^{-1})\ge-q.$$
The exact normalized bilinear map
$$x*_t y=m_t(D_t^{-1}x,L_t^{-1}y)=C((C^{-1}x)b^{-1}a^{-1}(C^{-1}y))$$
is a unital associative $\mathcal R$-algebra multiplication: over $K$ it is isomorphic to $A_S$ via
$$H_t(x)=b^{-1}a^{-1}C^{-1}x,\qquad H_t^{-1}(z)=C(abz).\tag{7}$$
The unit over $\mathcal R$ is $u_t=m_t(e,e)$, and associativity over the fraction field implies the exact identities over $\mathcal R$. All structure coefficients of $*_t$ are regular and congruent to those of $A_B$ modulo $t^h$, because the corrections $L_t^{-1},D_t^{-1}$ are identity modulo $t^h$. Since multiplication in the fixed source is integral, (7) gives the crucial bounds
$$v(H_t)\ge-2q,\qquad v(H_t^{-1})\ge-q.\tag{8}$$

This is a quantitative version of near-unit isotope normalization; the unquantified equivalence of algebra and tensor degeneration for a unital target is due to Bläser–Lysikov (MFCS 2016, Theorem 3.2). The explicit pole estimates and their use below are necessary here; the general equivalence by itself does not bound the order.

## 4. Idempotent lifting and rigidity force the actual cochain valuations

In the regular algebra $(\mathcal R^{N_m},*_t)$, lift the primitive complete orthogonal vertex idempotents of its special fiber $A_B$ to pairwise orthogonal idempotents $e_v(t)$ summing to $u_t$, with $e_v(t)=e_v+O(t^h)$. Here is an explicit existence argument in any characteristic. For a tentative lift $x$ with $x^2-x\in t^h A$, its derivative $2x-1$ is a unit (modulo $t$ its square is 1); this derivative commutes with $x$ and its defect. The Newton step $x-(2x-1)^{-1}(x^2-x)$ squares the order of the defect, staying unchanged modulo $t^h$. Completeness gives an idempotent. Repeat in the corner of the complement of the already lifted orthogonal idempotents, starting each subsequent lift by compressing the old vertex with that complement, and assign the final remaining complement to the last vertex. This preserves the congruence modulo $t^h$, orthogonality and the sum. No division by the characteristic is used; invertibility is over the complete ring.

For every directed arrow $a\to b$ of $G$, let $x_{ab}(t)=e_a(t)*_t x_{ab} *_t e_b(t)$. Along with the lifted $e_v(t)$ these reduce modulo $t^h$ to the old physical basis. They form an $\mathcal R$-basis (unit determinant), adapted to the Peirce decomposition. In particular, each corner has exactly the same rank 1 or 0 as the designated corner in $A_B$. This follows also directly by decomposing the algebra into the images of mutually orthogonal endpoint projections: the listed basis vectors already each belong to their designated corner, and together they are a basis of the whole module. Every structure coefficient in this lifted basis agrees with the prescribed target coefficient modulo $t^h$.

Apply $H_t$ from (7) to the lifted idempotents, obtaining $f_v$ in $A_S\otimes K$. They are complete orthogonal and their diagonal corners have dimension one. In the split semisimple quotient $K^{|V(G)|}$ each nonzero idempotent projects to a nonempty indicator on the vertices (if its image were zero it would be nilpotent); dimension one of its corner forces that indicator to have exactly one position, since the corner projects surjectively to the corresponding quotient subalgebra. Completeness gives a permutation $\pi$ of the vertices.

Normalize the isomorphism by the explicit source element
$$u=\sum_v e_{\pi(v)} f_v.$$
It satisfies $u f_v=e_{\pi(v)}u$ by orthogonality. Modulo the radical $J$ of $A_S$ it is the unit. As $J^3=0$, write $u=e+j$ and $u^{-1}=e-j+j^2$. From (8) and the regularity of the lifted idempotents, $v(u),v(j)\ge-2q$, hence $v(u^{-1})\ge-4q$. The algebra isomorphism $\widehat H_t=\operatorname{Ad}_u\circ H_t$ now takes each lifted idempotent to its canonical permuted vertex and satisfies
$$v(\widehat H_t)\ge-8q,\qquad v(\widehat H_t^{-1})\ge-7q.\tag{9}$$
Indeed $\operatorname{Ad}_u$ and its inverse each have entry valuation at least $-6q$, as source algebra products have integral coefficients.

The permutation $\pi$ preserves the corner dimensions of source and target, so it is an automorphism of the common directed graph $G$. Section 2's unique longest-path and attachments prove it fixes every vertex. Thus for every edge there is a nonzero Laurent-series scalar $s_{ab}(t)$ with
$$\widehat H_t(x_{ab}(t))=s_{ab}(t)x_{ab}.$$
The basis change to the lifted basis and its inverse are regular; (9) implies that the scalar weight $w_{ab}=v(s_{ab})$ is an integer with
$$-8q\ \le w_{ab}\ \le7q.\tag{10}$$
In fact the lower bound is obtained by applying $\widehat H_t$ to an integral basis vector, and the upper bound by applying its inverse to the fixed source arrow and reading the coefficient in the regular lifted basis.

For each of the source faces $(a,b,c)\in\mathcal S$ the actual product in the lifted algebra is $x_{ab}(t)*_t x_{bc}(t)=\lambda_{abc}(t)x_{ac}(t)$, whose scalar is regular by the one-dimensional corner. Applying the isomorphism gives the identity
$$s_{ab}s_{bc}=\lambda_{abc}s_{ac}.$$
Every face of $\mathcal B$ has $\lambda_{abc}\equiv1\pmod{t^h}$, hence integer cochain period $w_{ab}+w_{bc}-w_{ac}=0$. For the one removed face $F_*$, the scalar reduces to zero modulo $t^h$ but is not identically zero (the source product is nonzero and the isomorphism has nonzero scalars). Therefore its period $h_*=v(\lambda_{F_*})$ is at least $h$. These are actual identities for **any** local-map degeneration in (5), not assumptions about a diagonal witness or the existence of a constant leading basis.

Now restrict the edge valuation cochain to $G_0$. By (3) the period on the length-six cycle $\widetilde C_m$ is $2^m h_*\ge2^m h$. Each of its six signed summands has absolute value at most $8q$ by (10), so
$$2^m h\le48q.$$
This proves the lower bound.

## 5. Formal order and the full quantitative barrier

For $h=1$, the unrestricted order is between $2^m/48$ and $O(2^m)$; for general $h$, both bounds scale linearly in $h$. Since $N_m=\Theta(m)$, the order is $2^{\Theta(N_m)}$. In particular no polynomial bound in the format dimensions, support size or the ordinary ranks of both tensors can provide witnesses for arbitrary fixed-source tensor degenerations. The example uses only one coefficient difference and a degree-one approximating orbit curve. Any exact polynomial local-map witness has degree at least $q/3$ in one matrix, since the product's degree is at most the sum of the three maximum entry degrees and has the nonzero coefficient at $t^q$.

The same result is intrinsically scale-invariant. For given arbitrary Laurent-series local maps whose output is $B_m+O(t^h)$, let $a_P=\min v(P)$ and similarly for $Q,R$. Multiply each by $t^{-a_P}$, etc. to make each integral. Their output becomes $t^q(B_m+O(t^h))$ with $q=-a_P-a_Q-a_R$. This $q$ is nonnegative because the new maps and source have integral coefficients and $B_m$ has unit entries. The theorem applies, giving the stated pole-budget lower bound. After a ramified Laurent reparametrization the ratio $q/h$ has the same lower obstruction. This does not depend on a restriction to polynomial curves in the source orbit.

The tensors are not equivalent by invertible local maps: the near-unit formulas with $t$ absent would turn such an isotope into an algebra isomorphism; conjugation of the complete idempotent sets and the same graph rigidity would make it preserve every edge line. The one different zero/nonzero product then contradicts equivalence. Accordingly the physical approximating orbit curve has **minimum polynomial degree exactly one**, but the local degeneration order is exponential.

## 6. Prior-art boundary

* Bläser–Lysikov, *On Degeneration of Tensors and Algebras*, MFCS 2016, Theorem 3.2, https://drops.dagstuhl.de/storage/00lipics/lipics-vol058-mfcs2016/LIPIcs.MFCS.2016.19/LIPIcs.MFCS.2016.19.pdf . They establish the qualitative unital-target equivalence between tensor and algebra degenerations by sandwiching. Section 3 gives directly tracked valuation bounds; Section 4 adds the rigid one-dimensional corner argument and the integer cocycle forcing mechanism.
* Ganesh–Koiran–Oliveira, *Polynomial Bounds on Degeneration Order from Commutativity Properties of Tensor Slices*, arXiv:2608.10179 (Aug 2026), https://arxiv.org/abs/2608.10179 . This studies error degree and order for border rank from the unit tensor, improving the old Lehmkuhl–Lickteig exponential upper bound for classes of tensors. Our lower bound is for **arbitrary fixed source**, not a lower bound for unit-to-border approximation or a claim that their polynomial-order problem is resolved.
* Derksen–Makam, arXiv:1902.10773 and arXiv:2107.06838, prove exponential lower bounds for invariant-generating/null-cone equations in certain tensor actions via torus and stabilizer machinery. These are polynomial equation degree obstructions, not bounds on the degree or leading order of arbitrary local maps along an existing orbit degeneration. Our integer period relations derive from the explicit associative algebra corner structure, not an invariant-degree-to-order inference.
* Recent Ganz, *Defining degree and universal linear sections of the unit tensor orbit closure*, https://hexagonmath.org/pdf/2612.02199v1 , has lower bounds on degrees of polynomials separating a nonmember, a distinct question from the order of a local-map witness for a member. No claim is made to an equal-scope border-rank lower bound.

Fresh prior searches for arbitrary tensor-to-tensor degeneration order lower bounds, generic polynomial-map degeneration degree, and exponential contraction weights found no equal-scope unrestricted binary example with degree-one orbit curve. The new proof handles all nonmonomial maps via the regular unital isotope and lifted Peirce scalar extraction. This is an exact algebraic result over every field, no hardware or numerical-rounding claim.

The accompanying standard-library Python verifier has 979,257 exact controls. It constructs 12 actual complexes (through m=32 and side N=13,681), checks the literal signed subdivision-chain forcing identity, all physical face periods, all sparse multiplication coefficients, both full associative product tables, radical-cube zero, actual anchor uniqueness and the diagonal orbit curve. It also constructs 15 actual non-diagonal Laurent isotopes (characteristics zero, 2, 3, 5 and 101, precision 1, 2 and 4), and checks the physical inverses, near-unit normalization, idempotent conjugations, corner scalars and pole ledger. The immutable proof underwent independent hostile review; the exact verifier has independently reproduced byte-identically. Run bash replay.sh. Finite controls are not substitutes for the full arbitrary-map proof.
