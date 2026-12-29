# A polynomial degree gap above three times the dimension

Let $W(p,d)$ be the largest, over nonzero complex homogeneous forms of degree $p$ on ordinary three-tensors of dimensions at most $d$, of the fewest pure summands needed for a nonzero evaluation. Write $\alpha_r$ for the least degree of a nonzero equation for sums of $r$ pure tensors or their closure, with value infinity for the zero ideal.

**Theorem.** For integers $p,d\ge1$,
$$
 W(p,d)\le 3d+6000p^{9/10}.
 \tag{1}
$$
In particular $\alpha_{\lfloor cd\rfloor}=\Omega_c(d^{10/9})$ for each fixed $c>3$. The [earlier bound](../subdense-secant-equation-degree-and-linear-rank-barrier/README.md), denoted by S below, gave this exponent for $c>12$. At $c=3$ the additive error in (1) precludes this inference. The [effective endpoint estimate](../quantitative-cubic-secant-endpoint/README.md) applies there.

We use the polarization, independent bank projections and type conventions of S Section 1. In a block average the positions separately in each of the three tensor powers, called banks. A partition into blocks is a witness if the product of those averages is nonzero on the given vector. A witness of size $r$ gives a nonzero coefficient in evaluation on a weighted sum of $r$ pure points, and conversely. We may select nonzero central types at each active step and keep arbitrary spectators. Height is the number of rows of a partition. Restricting to fewer positions cannot increase it.

The proof combines two estimates. Slots with two odd factors are controlled together by powers of a polynomial in a skew pencil. Slots with one odd factor are controlled together by testing all three ways to omit a bank. Treating the three choices of odd bank separately in the latter estimate would charge the large height three times.

## 1. A span of products of Pfaffian coefficients

In each bank take an odd space $O_a$ of dimension $Q+U$ with parts of dimensions $Q,U$, called first and second. An even space $E_a$ is ordinary. On words, an interchange of adjacent odd letters has an extra minus sign. Equivalently, on a specified subset of odd positions their permutation action is twisted by sign. Permutations between subsets transport the order with this sign. In passing from bank order to slot order multiply by the sign reordering **all** odd factors, depending on their actual positions. Then two slots with two odd factors each exchange with positive sign. These conventions are the induced representations in [the cubic argument](../cubic-secant-equation-threshold-and-directional-budgets/README.md), Section 4.

Consider a simultaneous invariant on $s$ slots, each with two odds and one even, with at least one of the odds first. Assume in each bank the Specht types on the odd positions in the signed action have height at most $D$, on each assignment of odd positions. We claim the cost is at most
$$
 2D+(3Q-1)(3w^2+1),\qquad w=Q^2+2QU .
 \tag{2}
$$
We can take $s,D>0$ with integral $D$ and fix a nonzero spectator coordinate. In slot order this is a symmetric tensor, represented as a homogeneous polynomial $f$ of degree $s$ in slot variables. For a given missing bank there are $w$ allowed pairs. Each point of evaluation gives at most $w$ vectors of even coordinates there. Choose a nonzero evaluation and project the even factors onto at most $w$ coordinates in suitable bases retaining this evaluation. Equivalently apply the map dual to the inclusion of the span of these vectors. Extend by zero padding. Such a map on all even letters in a bank intertwines every permutation, so a witness after compression suffices.

First allow **all** pairs between distinct banks, retaining the polynomial $f$ with zero coefficients on the forbidden variables. Write $X_{ij,e}$ for a variable indexed by odd letters in increasing bank order and an even basis letter in the missing bank. Make the skew pencil with upper entries $\sum_e X_{ij,e} z_e$ across banks and zeros within banks. Let $V_r$ in a fixed degree be spanned by products of at most $r$ coefficients in $z$ of principal Pfaffians. Entries of degree one supply all variables.

Here are two features of this description.

* In the signed tensor model, restrict to the two-odd slots. The test vectors for a single independently symmetrized block, projected to these slots, span exactly the single Pfaffian coefficients in that degree. Indeed separate symmetrization gives exterior multiplication of the odd letters and commuting multiplication of the even ones. On a bank-word orbit with repeated odd letter the projection is zero. Otherwise the invariant line maps to a nonzero monomial and distinct orbits have distinct monomials. Thus the adjoint coefficient vectors span the test space. In slot order the coefficient generating expression for $b$ slots is the $b$-th exterior power of $\sum_{i<j,e}X_{ij,e}z_e\,e_i\wedge e_j$, whose coordinates are $b!$ times the Pfaffians. Products on disjoint blocks followed by diagonal averaging correspond to polynomial products, since the total slot parity is even. This proves that a simultaneous invariant orthogonal to $V_r$ is killed by all such witnesses. It holds also on setting forbidden entries to zero, by restricting test vectors before pairing with the input. The polynomial inner product here is the tensor inner product on symmetric tensors, with the induced monomial norms.
* In the full variable space $V_r$ is invariant under the three odd general linear groups by exterior multiplication. Under all such substitutions every monomial of $f$ has degree at most $D$ in each individual odd coordinate. Indeed Schur-Weyl duality and the sign twist transpose the signed types, giving first row at most $D$ in the ordinary odd general linear actions. Every weight then has individual counts at most $D$, for example by column alternation. This argument uses the type of the original vector in the **full** space. It does not infer a type bound from a projection discarding forbidden entries. The same degree cap with $kD$ holds for $f^k$, so all general linear types in its span have first row at most $kD$ by taking highest weights.

We have $f^k\in V_{2kD}$ for all sufficiently large $k$. Otherwise take the nonzero orthogonal component of $f^k$ perpendicular to that span in degree $ks$. The projection commutes with the odd unitary groups, hence preserves the type caps. Returning to the signed model, every odd height is at most $kD$ and every even height at most $w$. Induction from the two sets of positions gives overall bank heights at most $kD+w$ by the Littlewood-Richardson rule. A nonzero central component would therefore be realizable in ordinary dimension $kD+w$, and still killed by all partitions of at most $2kD$ blocks. Central projections commute with those tests. This contradicts the strict fixed-ratio bound from [Theorem A](../cubic-secant-equation-threshold-and-directional-budgets/README.md), applied with constant $K=s/D$ and dimension $kD+w$. Indeed its limiting coefficient is strictly below two, so the cost is eventually below $2kD$. Here $Q,U,D,s,w$ are fixed before increasing $k$.

Now set the second-second entries to zero in this **membership identity**. The surviving generators are homogeneous of degree at most $h=3Q$ since each matching edge uses a distinct first coordinate. There are $3w^2$ variables. Write $g$ for these Pfaffian coefficients and $n=2D$. Padding with powers of $t$, a power of $t^n f$ lies in $\mathbb C[t,tg]$, so it is integral over this algebra. Also $s\le hn$ by the same membership.

For completeness the span deduction of S Section 5.2 applies to any such homogeneous list containing the individual variables. Homogenize via $t=z^h$, $X\mapsto X/z$ with a fresh $z$. The image of $t^n f$ is $y=z^{hn-s}f$. The algebra generated by $z^h,z^{h-\deg g}g$ is integral over one generated by at most $N=3w^2+1$ linear combinations of that list. Indeed, while dependent use a homogeneous relation and change coordinates to make it monic in the last generator, then discard that generator. The remaining independent list has length at most the ambient dimension. Let $J$ be the ideal generated by the smaller list. Taking degree $hnm$ in a monic relation of degree $m$ gives
$$
 y^m+\sum_{i=1}^m c_i y^{m-i}=0,\qquad c_i\in J^{ni}.
$$
For $n>N$ this gives $y\in J^{n-N}$. To recall the argument, a failed membership in that degree is a failed linear system. Specialize its finitely many coefficients, the relation and ideal expressions, and an inverse of a minor witnessing the rank increase, into a finite field as in S Section 5.2. This is possible by taking a maximal ideal of the finitely generated nonzero integer algebra with that inverse adjoined. Its residue field is finite by Zariski's lemma and the impossibility of generating a number field as a ring over the integers. In this field for any sufficiently large power $P$ of the characteristic we have $y^P\in J^{n(P-m+1)}$ by induction in the relation. This exponent exceeds $(n-1)P$. In a product of that many generators with exponents $a_i$, $\sum\lfloor a_i/P\rfloor\ge n-N$. Thus $y^P$ belongs to the ideal generated by $P$-th powers of products of $n-N$ generators. Expand coefficients over the ring of $P$-th powers in the monomial basis of exponents below $P$. The constant residue class gives membership of $y$ by injectivity of Frobenius, a contradiction.

Dehomogenize. The $n-N$ factors cost at most one generator each, and coefficients of degree at most $hN$ cost at most $hN$ single variables. For $n\le N$ simply use $s\le hn$. Taking homogeneous degree $s$ proves membership with cost $n+(h-1)N$. The test-space description gives (2) since a nonzero vector in this span cannot be orthogonal to all of it.

## 2. Simultaneous growth on slots with one odd factor

Suppose now each slot has just one odd factor, in bank $a$ for species $Y_a$. Suppose each bank has odd height at most $D$ and even height at most $H\ge1$. On $p$ such slots the cost is at most
$$
 D+16p^{2/3}H^{1/3}.
 \tag{3}
$$
Select the total odd counts in each bank and a nonzero tuple of odd types. These projections are defined fiberwise on the subsets of odd positions by the corresponding central idempotents, transported over all assignments. They commute with the entire permutation group in each bank. In particular they preserve the one-odd support, since on an assignment they act within that assignment. Work in bank order.

At $s$ active slots let $M$ be the largest current odd height. If $M\le s^{2/3}H^{1/3}$, fix a nonzero assignment of the slots to the three species. Its test commutes with the blocks acting separately within the three parts, because each bank has uniform odd or even designation on each such part. S (7) for one tall bank, applied successively, costs at most
$3M+3\sum_a p_a^{2/3}H^{1/3}\le12s^{2/3}H^{1/3}$,
where $p_a$ are the current species counts. This finishes the tail.

Otherwise take a largest surviving block $S$ of size $b$ and normalize $\psi=P_S F$. Untouched slots still have exactly one odd factor. In bank $a$ let $L_a$ be the number of odd tail positions and $J_a$ the sum of transpositions between odd head and odd tail positions, preserving the assignment. On an odd tail type $\nu^a$, write $U_a$ for the sum of lengths of the parent odd columns not touched by the strip down to $\nu^a$. On each assignment the head odd positions are symmetric in their signed action. Hence by the content subtraction in S Section 4,
$$
 L_a+J_a\ge U_a .
$$
Indeed if $b_a$ is the number of head odds in that bank and $I$ the selected columns of lengths $n_i$, then $J_a$ acts by $\sum_{i\in I}(i-n_i)-\binom{b_a}{2}\ge b_a-\sum_{i\in I}n_i$. This includes empty strips.

Omit bank $A$. For each tail position $j$, the enlarged averages in $B,C$ applied to $\psi$ vanish by maximality, simultaneous invariance of the original vector and absorption, as in S (5). Split into fibers according to the tail subset $T$ carrying an even in $A$. Each fiber still satisfies that vanishing, since neither average acts in $A$. On the fiber sum the expectations for $j\in T$, multiplying by $(b+1)^2$. The coset expansion has the following terms.

* The identity contributes $|T|=L_B+L_C$ per unit squared norm, interpreted on each assignment.
* Each of $b^2$ paired-swap families costs at worst $-H$ per unit squared norm. Group the two selected head registers and the corresponding tail registers in $B,C$. The tail on $T$ is simultaneously invariant and its complement in $A$ has height at most $H$. This is precisely the register argument of S Section 2. One may embed the two whole active bank actions in ordinary tensor powers with spectators first. The fiber is selected in $A$ alone.
* A single swap in $B$ between an odd and an even changes the number of odds at the untouched slot and has zero expectation. The even-even sum costs at worst $-bH$ by the added-box bound on the even tail subset, conditioning on the assignments. The odd-odd sum is exactly $J_B$, since all odd tail positions of $B$ are in $T$. The same facts hold for $C$.

Thus $\langle U_B+U_C\rangle\le(2b+b^2)H$ after summing fibers. Repeat for all three omissions and divide by two. Some supported tail has
$$
 U_A+U_B+U_C\le\tfrac32(2b+b^2)H\le\tfrac92 b^2H.
$$
Choose these tail types by the commuting transported projections. The even heights remain bounded by branching. If the maximum odd height drops, charge one unit to that drop. Otherwise a tallest column was missed, giving $M\le(9/2)b^2H$. Since $M>s^{2/3}H^{1/3}$, charge each of the removed slots at most $(3/\sqrt{2})(H/s)^{1/3}$. Summing this decreasing majorant at the integers through $p$ costs less than $4p^{2/3}H^{1/3}$. The drops cost at most $D$ and the final low-height tail gives (3).

## 3. Separating three regions by counts

Select a nonzero triple of types and set
$$
 Q=\lceil p^{1/10}\rceil,\quad U=\lceil p^{3/10}\rceil,\quad
 H_1=\lceil p^{9/10}\rceil,\quad H_2=\lceil p^{7/10}\rceil .
$$
Cut each diagram into the first $Q$ columns, the next $U$ and the remaining diagram. The three pieces have respective heights at most $d,H_1,H_2$, by counting boxes. Embed in the induced product of their representations, possible by the Littlewood-Richardson rule (transpose the diagrams and add row lengths). Realize the first two pieces in sign-twisted tensor powers of dimensions $Q,U$ and the last in an ordinary tensor power of dimension $H_2$. Use the common odd sign on the first two kinds. This is equivalent to the induced action since its restriction to the stabilizer of each assignment is the required product. All embeddings are equivariant isometries with multiplicity coordinates as needed.

Among supported assignments maximize the number of entirely odd slots. Fix a set of that size carrying them and use singletons there. There are at most $(Q+U)^3$ such slots, since their simultaneous action is alternating on a local space of that dimension. Conditioning here commutes with every remaining operation. No entirely odd slot remains on the tail.

Classify the remaining slots by the pair of counts of first and second odds. Choose a supported assignment maximizing the number $a$ of $(2,0)$ slots. Split the positions as follows in that assignment.

* Region X contains $(2,0),(1,1)$, with multiplicities $a,b$.
* Region Y contains $(1,0)$.
* Region Z contains the rest, all with zero first count.

Project only onto the **total counts** $(2a+b,b)$ on X, $(|Y|,0)$ on Y and zero first count on Z. This commutes with separate bank permutations inside each region. It enforces exactly the indicated supports. Indeed every X slot must have two odds. If $x$ of them are $(0,2)$, the first count forces $a+x$ of type $(2,0)$, so $x=0$ by maximality. No $(2,0)$ can remain elsewhere. The Y totals now force one first odd in every Y slot. The nonzero projected vector is separately simultaneously invariant on the regions.

Apply (2) to X with $D=d+H_1$. For clarity, upon specifying the union of odd positions in any bank, its odd action there is induced from restrictions of the two kinds, hence has height at most $d+H_1$ by branching and the Littlewood-Richardson rule. This remains true with the region counts because these tests are invariant within the region. Apply (3) to Y with $D=d$ and $H=H_2$. On Z the heights are at most $H_1+H_2$ by the same restriction and induction argument. Use S (11), costing at most $12(H_1+H_2)+3000 p^{9/10}$. Work successively with the other regions as spectators. The projections on counts commute with the combined block witness, so its success certifies the original input.

Finally $w\le3QU$ implies $(3Q-1)(3w^2+1)\le84Q^3 U^2\le2688p^{9/10}$. The singletons cost at most $64p^{9/10}$, the extra $2H_1$ at most $4p^{9/10}$, the Y error at most $21p^{9/10}$ and the Z cost at most $3048p^{9/10}$. Their sum proves (1). In particular all degrees $p\le((r-3d)/6000)^{10/9}$ are excluded when $r>3d$.

The proof is nonconstructive in the choice of a witness. It yields no explicit tensor of large border rank, and does not settle the optimal exponent. The strict fixed-ratio result used for powers requires no rate uniform in the degree of the starting polynomial. External review and formal verification are pending.

## 4. Replay and proof dependencies

Run `./replay.sh` with Python 3.10 or later. The standard-library verifier reproduces `verified.json` and the replay rejects success with `-O` or `-OO`. Use `shasum -a 256 -c SHA256SUMS` for file integrity.

The verifier compares 1,071 complete polynomial rows of the restricted bank projection with Pfaffian expansions, including 921 vanishing rows. The block sizes are one through three with one first and one second coordinate in each bank, and one or two even letters. It checks signs and coefficients by literal permutation sums, including the factorials for repeated even variables. There are also 5,004 region multisets, 87,426 parity-changing swaps, 1,368 omitted-bank equalities including 81 vanishing extensions, and 4,901 horizontal strips. The small examples test algebraic identities. They cannot establish the asymptotic fixed-ratio input or the membership argument over arbitrary dimensions.

For the logical dependencies, Section 1 needs only a strict fixed-ratio bound for ordinary tensors. Either [the three-factor proof](../three-factor-secant-endpoint-and-compression-rank/README.md) or Theorem A of the cubic argument suffices. Section 2 uses S (5) and (7), and Section 3 uses S (11). The effective rate at twice the dimension is independent of the estimate proved here.
