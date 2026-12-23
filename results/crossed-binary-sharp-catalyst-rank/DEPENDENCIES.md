# Passed companion proof extracts

The following theorem excerpts are included for the no-bare- or ordinary-graph restriction and the full tagged saturation facts. The advertised conclusion here does not rely on the additive-helper theorem.

# All ordinary graph returns and all additive helpers fail for exact binary crossing

December 23, 2026. A signed exact result for ordinary graph contractions over **every field**. It does not assert a geometric-border lower or an ordinary square scalar-rank record.

Let \(S\) be the ordinary binary square on \(ABCD\) and \(T\) the two opposite binary wires. For any one finite ordinary graph tensor \(C\) on the same labels (independent pairing wires on **all six possible pairs**, with arbitrary positive integer widths), and any finite four-tensor \(D\),
\[
                     (S\boxtimes C)\oplus D
                \not\longrightarrow (T\boxtimes C)\oplus D
                    \qquad\text{exactly}.
\]
Thus arbitrary signed charts and simultaneous arbitrary additive assistance do not rescue the exact binary comparison with an ordinary graph returned. A graph may have disconnected support or parallel edges; its factors remain ordinary independent pairing wires. A **nonuniform tagged direct sum of distinct graph tensors** is not one graph tensor, and is not excluded. Indeed the tensor power of two ordinary squares converts exactly, so a nonordinary copy-stage sum can act as a multiplicative catalyst. Neither distinction is cosmetic.

The local finite exact threshold is more general. Let the input square widths around \(ABCD\) be \(g,s,h,r\), with \(g\le2\), and ask for diagonal wires of widths \(r,s\). Even after returning any one ordinary graph tensor, the comparison exists **if and only if \(h\ge rs\)**. In particular widening the returned wires on either side of either cut does not lower this threshold.

## 1. Strip the two internal returned wires

Write the returned widths on \(AB,CD\) as \(a,b\); the remaining returned widths on \(BC,DA,AC,BD\) are \(c,d,m,n\), respectively. A missing factor has width one. The two sides of the \(AB|CD\) cut both have rank
\[
                            N=rs\,c d m n.
\]
Let \(G,H\) be the two grouped maps on the exposed cut indices, each with \(N\) columns. Their operator Schmidt ranks across their respective two vertices are at most \(ga,hb\), since only the internal source wire on each shore is summed. The cut equality and its full rank imply that both column images equal the corresponding target marginal images, and that both maps are injective.

The target marginal on \(AB\) is the space consisting of the fixed \(a\)-dimensional pairing tensor on the returned intra-shore wire, tensored with a full unrestricted space on the remaining output indices; similarly on \(CD\) with width \(b\). Therefore exactly
\[
                   G=\mathrm{EPR}_a\otimes G_0,\qquad
                   H=\mathrm{EPR}_b\otimes H_0
\]
after reordering factors. This factors the fixed pairing out of **every** column, not just out of the total output. The operator Schmidt rank of each display is the product of the fixed pairing rank and the reduced operator Schmidt rank, by the usual Kronecker rule for the relevant two-vertex reshaping. Consequently the square invertible \(N\times N\) reduced maps satisfy \(\mathrm{sr}(G_0)\le g\), \(\mathrm{sr}(H_0)\le h\).

## 2. Two different cut permutations and the rank-two refold

Across the cut before grouping, the source pairing is a permutation \(\Pi_S\) and the desired pairing is a different permutation \(\Pi_T\). Suppress the stripped intra-shore factors. The exact equation is
\[
           G_0\Pi_S H_0^{\mathsf T}=\Pi_T,\qquad
           G_0^{-1}=\Pi_S H_0^{\mathsf T}\Pi_T^{-1}.
\]
Let \(\tau\) transpose the entire \(A\) component of a square operator on the \(AB\) exposed sizes \(rmd,snc\). Every invertible operator \(G_0\) of operator Schmidt rank at most two satisfies \(\tau(G_0^{-1})=\tau(G_0)^{-1}\). For a generic pair of terms with invertible first left factor, factor it as
\[
 (A_0\otimes I)(I\otimes B_0+C_0\otimes B_1).
\]
The right parenthesis and its inverse lie in \(K[C_0]\otimes\operatorname{End}(K^{snc})\) by the Cayley–Hamilton inverse. Partial transpose is multiplicative when the first-factor algebra is commutative. Transposing the \(A_0\) factor reverses its position, giving the identity. Work over the algebraic closure, then clear the nonzero determinant denominator on the dense parameter set. This yields the identity on the whole invertible rank-two parameter locus, including every field characteristic.

Track a single dyad of \(H_0^{\mathsf T}\). Its entry is
\[
 P(v,k,\gamma;\,a_0,i,\gamma')\; Q(u,l,\delta;\,b_0,j,\delta'),
\]
where \(u,a_0\) have width \(r\), \(v,b_0\) width \(s\), \(i,k\) width \(m\), \(j,l\) width \(n\), \(\gamma,\gamma'\) width \(c\), and \(\delta,\delta'\) width \(d\). Before refolding, \(P\) is the \(C\) matrix and \(Q\) the \(D\) matrix. The source cut reads the \(AB\) raw row as \((u,k,\delta;\,v,l,\gamma)\). The target cut reads the \(AB\) physical column as \((a_0,i,\delta';\,b_0,j,\gamma')\). In particular the \(BC,DA\) spectators are **not exchanged in the same way as the fresh crossed digits**. After \(\tau\), the row is \((a_0,i,\delta';\,v,l,\gamma)\) and the column \((u,k,\delta;\,b_0,j,\gamma')\). Regroup by the variables occurring in \(P\) and those in \(Q\). The rank of the reshaped \(P\) is at most \(mc\), using its column \((k,\gamma')\); the rank of the reshaped \(Q\) is at most \(nd\), using its row \((l,\delta')\). The dyad becomes their Kronecker product up to permutations. Its rank is thus at most \(mncd\), and \(h\) terms give at most \(h mncd\). On the other hand \(\tau(G_0^{-1})\) is invertible of rank \(rs mncd\). Therefore \(h\ge rs\).

For equality one may ignore the \(AB\) source digit, route the \(r\) bit from \(A\) through \(D\) to \(C\) and the \(s\) bit from \(B\) through \(C\) to \(D\), using the two independent digit factors on \(CD\), and tensor the unchanged return. This is a literal zero-one chart over the integers. Reduction at a maximal ideal extends exact impossibility to nonzero commutative coefficient rings.



---

# Exact direct-sum cancellation at saturated graph cuts

December 23, 2026. All comparisons are exact linear restrictions of ordinary graph-index contractions. In particular this rules out every finite uniform GHZ return for the binary crossed square, over every field, including characteristic two. It is not a geometric-border statement or an ordinary square scalar-rank result.

Let \(G_i\) be finite weighted ordinary graphs on one labelled site set \(V\), and let \(T_j\ne0\) be arbitrary output tensors on that set. A missing edge has width one; combine parallel edges by multiplying widths. Write \(w_{i,e}\) for the resulting width and \(M_i(C)=\prod_{e\in\delta(C)}w_{i,e}\) for the source cut rank. Suppose there is one restriction
\[
             \bigoplus_i G_i\longrightarrow\bigoplus_j T_j .
\]
Call a cut saturated when \(\sum_i M_i(C)=\sum_j \operatorname{rk}_C T_j\). Make a graph \(H\) on the same labels by marking selected pairs \(uv\) for which the two-site shore \(\{u,v\}\) is saturated. Assume \(H\) is connected and some saturated cut crosses at least two marked pairs.

**Then every individual source copy in the given map sends its entire nonzero image into one target sector \(j\).** At every saturated cut the induced assignment obeys
\[
       \sum_{i\text{ assigned }j} M_i(C)=\operatorname{rk}_C T_j .
\]
In particular, if the number of copies equals the number of nonzero target sectors, the assignment is a bijection and each matched single-copy restriction exists. Thus a common uniform GHZ factor cancels under these hypotheses. The theorem does not impose monomial, nonnegative, or common local maps across source copies.

## 1. Saturation separates every crossing pair of target sectors

Write \(\phi_{u,i}\) for the map on the input bank of source copy \(i\) at site \(u\). Its output projects to the physical bank \(V_{u,j}\) in each target sector \(j\). Let \(S_i\) be the output tensor from source copy \(i\) alone, using the given charts; \(\sum_i S_i=\bigoplus_j T_j\) in the common output spaces.

Across any cut \(C\), before the local maps the ordinary graph tensor is factored through the exposed tuple of cut indices of size \(M_i(C)\), with a column bank on each side. Let \(L_{i,C},R_{i,C}\) be the two resulting column maps after restriction. Concatenate the banks over all \(i\). At saturation
\[
    \operatorname{Flat}_C(\textstyle\bigoplus_j T_j)
       =[L_{i,C}]_i[R_{i,C}]_i^{\mathsf T}
\]
has rank exactly the full number of columns. Both concatenated banks are injective, and their images are exactly the two marginal spaces of the target flattening. This is purely linear algebra over the ground field. Individually \(\operatorname{rk}_C S_i=M_i(C)\).

Apply this to a marked pair \(e=uv\), using the shore \(\{u,v\}\). The shore image lies in \(\bigoplus_j V_{u,j}\otimes V_{v,j}\), so every mixed sector \((j,l)\), \(j\ne l\), vanishes **for every exposed raw two-site input tuple and separately for each source copy**. The only internal wire of this shore is \(e\) (if absent, it is the trivial width-one wire). Let \(U^e_{u,j}\) span the \(e\)-coordinate vectors obtained by restricting \(\phi_{u,i}\) to output bank \(j\), testing a physical coordinate, and fixing all its other raw indices. Define \(U^e_{v,l}\) in the same way. All mixed pairings vanish:
\[
                       U^e_{u,j}\perp U^e_{v,l}\qquad(j\ne l).
\]
No linear independence of those banks at either endpoint is asserted or needed. For the same-sector pairing let \(r_{i,e,j}\) be its rank. The pairing on the direct sums of the displayed banks is block diagonal, so its rank is \(\sum_j r_{i,e,j}\). It factors through the single ambient \(w_{i,e}\)-dimensional pairing even when banks overlap, hence \(\sum_j r_{i,e,j}\le w_{i,e}\).

The same mixed-pair vanishing implies that any nonzero coefficient of \(S_i\) has matching sector labels at the endpoints of every marked pair. Since \(H\) is connected, \(S_i\) is itself a direct sum over the target sectors. Denote the corresponding blocks by \(S_{i,j}\). A live block \(S_{i,j}\ne0\) has \(r_{i,e,j}\ge1\) for every marked pair: a zero same-sector pairing annihilates its entire contraction.

## 2. Two marked cut edges prohibit splitting one copy

Fix the saturated cut \(C_*\) with at least two marked crossing pairs. In a single live sector \(j\), factor each marked crossing pairing through its actual rank \(r_{i,e,j}\); this is an ordinary rank factorization of independent edges on distinct local factors. The rank across \(C_*\) is bounded by the product of those ranks and the unmarked original widths. Since the sector blocks are a direct sum, the full rank of source image \(i\) is at most
\[
   \Big(\prod_{e\in\delta(C_*)\setminus H} w_{i,e}\Big)
   \sum_{j\ {\rm live}}\prod_{e\in\delta(C_*)\cap H} r_{i,e,j}.
\]
If two sectors are live, the sum is strictly below the product of the sums over \(j\): choose one live label on one of the marked crossing pairs and another live label on a second; the resulting positive mixed term occurs only in the product. Thus the bound would be strictly less than \(M_i(C_*)\), contrary to §1. Every source image has one live sector. At each saturated cut the column banks for different source copies are independent on **both** shores, so within a sector the assigned pieces have additive ranks. This gives the asserted equality, and each nonzero target sector receives a copy. Equal numbers force a bijection.

The second crossing pair cannot simply be omitted. On three sites a width-\(q\) two-edge star sends its centre basis vector \(e_{ab}\) to \(\mathbf 1_{a=b}e_a\), preserving the leaf labels. The result is a direct sum of \(q\) scalar sectors. The two pair shores containing the centre are saturated and form a connected marked graph, but no saturated cut crosses two marked pairs.

## 3. Crossed ordinary wire applications

For \(ABCD\) the ordinary binary cycle has rank four on both adjacent bipartitions \(AB|CD\) and \(AD|BC\); the two diagonal binary wires have the same ranks. All four adjacent pairs are therefore marked, and either cut crosses two marked pairs. Adding any fixed returned ordinary edge wires on the four labels multiplies the capacities on both sides by exactly the same cut factors and preserves the cancellation theorem.

Consequently any previously excluded exact single-copy conversion in this family remains excluded when any uniform GHZ factor is also returned. In particular the binary crossed square remains impossible in every field, even with both returned diagonal wires of arbitrary widths (use the independent exact rank-two partial transpose bound in the companion four-site packet). For the six-site hexagon with chord, group \(\{0,1,5\},\{2\},\{3\},\{4\}\); the graph is a binary square with one returned diagonal of width two. A uniform GHZ factor at the original six sites becomes the same uniform sector label on these four groups. Thus the original exact comparison is impossible with every finite uniform GHZ return over every field. The bare crossing in characteristic two has a strict geometric comparison; this paper makes no conclusion about geometric cancellation outside characteristic two.

More generally the proof gives a common assignment over all saturated cuts for heterogeneous graph source portfolios and arbitrary tagged target portfolios. The cut vectors cannot be used fractionally. It also handles a connected marked graph with missing supply edges, since those pairings simply have rank at most one.

