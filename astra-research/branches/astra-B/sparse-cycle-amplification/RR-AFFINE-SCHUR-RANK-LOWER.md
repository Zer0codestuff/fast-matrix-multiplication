# A Schur-block obstruction above the affine width-two dense-transfer lower bound

**Superseded quantitative bound.** The fully audited subsequent
[regular-mask proof](RR-REGULAR-SCHUR-FULL-LANE-LOWER.md) obtains a full
additional \(N\) over \(E+wN\), not the \(N/9\) stated in this
intermediate proof. The robust-quotient lemma and the detailed
zero-block controls here remain valid independent components.

**Candidate theorem for independent audit.** For the one-coordinate
affine incidence graph over labels \(\mathbb F_Q\), let
\(N=Q^2\), \(E=Q^3\), and \(T=T_{G,2}\) be its exact width-two
masked multiplication tensor. Over every data field, as Q ranges
over prime powers,
\[
                 R(T)\ \ge\ E+(2+1/9)N-O(Q^{5/3}).          \tag{1}
\]
This is a candidate **exact-rank additive** bound, not a border-rank
or exponent separation. The leading term still is \(E\).
The straightforward dense Vandermonde restriction already gives
\(E+2N+Q-3\) from
[Yang v3](https://arxiv.org/html/2609.14393v3); only the new
positive fraction beyond \(2N\) is at issue here. No claim is made
about publishing or comprehensive priority. The argument below
does not use the masked upper circuit, its bank, or any of its
restricted architecture. The roles of Schur compression and
removal are the novel steps to audit.

## 1. Notation and the large quotient-rank case

Extend the data field to an algebraic closure for the proof.
Consider an exact R-term decomposition
\[
           T(A,B)=W(\alpha(A)*\beta(B)),
\]
using coordinatewise multiplication in the term space \(\mathbb F^R\).
Every term is nonzero. We may assume \(R\le E+3N\), since a larger
rank already exceeds (1). The output map W is onto. For lane
covectors \(p(t)=(1,t)\) and annihilating lane vectors
\(q(t)=(-t,1)\), let
\[
 A_t=\{\alpha(u\otimes p(t)):u\in\mathbb F^N\},
 \quad B_t(v)=\beta(v\otimes q(t)),\quad K=\ker W .
\]
Then \(\dim A_t=N\), \(B_t\) is injective, and
\(A_t*B_t(\mathbb F^N)\subset K\), by the physical graph operator.
For generic \(t,u_0\), \(a_0=\alpha(u_0\otimes p(t))\) has all
coordinates nonzero and \(u_0\) itself has all coordinates nonzero.
Let \(J=a_0*B_t(\mathbb F^N)\), of dimension N. Define
\[
 L_u(v)=\alpha(u\otimes p(t))*B_t(v)\pmod J,\qquad
 \rho=\max_{t,u_0,u}\operatorname{rk}L_u                   \tag{2}
\]
on the open locus with \(a_0,u_0\) of full support. Equivalently
\(\rho\) is the generic value for the triple; all ranks are tested
by augmenting a polynomial generator for J, of fixed rank N.
It is at most N.

Take a generic \(u_1\) attaining this maximum for generic \(t,u_0\).
On every neighborhood \(u_0,u_1\) restrict independently, by
genericity. Complete them to \(Q\) row vectors
\(u_0,\ldots,u_d\), \(d=Q-1\), generically ensuring that their
restriction to each of the Q-element right neighborhoods is a
basis. Using the skew argument from the
[direct graph adapter](RR-GRAPH-SKEW-LOWER-IRREGULAR.md) §§2–3,
with width two, yields
\[
 R\ \ge\ E+2N+\frac{\rho}{2}
                    +\frac{d-4}{2d}\operatorname{rk}(L),       \tag{3}
\]
where \(L(x_1,\ldots,x_d)=\sum_i L_{u_i}(x_i)\). The refinement
uses Yang's skew lemma, not full strong normalization: it needs
only neighborhood independence and \(\rho\) as maximum rank of
combinations of the chosen L maps. That maximum is exactly
the global \(\rho\) in (2) because \(u_1\) attains it and arbitrary
linear combinations are among the global tests. As
\(\operatorname{rk}L\ge\rho\), for Q at least 5,
\[
                          R\ge E+2N+(1-2/d)\rho.            \tag{4}
\]
In particular we only need below the case \(\rho\le N/4\).

## 2. Maximum-rank compression and many coordinate blocks

For a fixed triple attaining \(\rho\) put \(P=\ker L_{u_1}\)
in the physical right space, of codimension \(\rho\). For any
row u, \(L_u(P)\subset\operatorname{im}L_{u_1}\). The elementary
reason is the linear-in-\(s\) coefficient of the
\((\rho+1)\)-minors of \(L_{u_1}+sL_u\): after choosing a full
rank \(\rho\times\rho\) upper-left block for \(L_{u_1}\) and
making all its other blocks zero, that coefficient is the
upper-left determinant times the corresponding bottom-right
entry of \(L_u\). All such minors vanish identically, since
every linear combination remains in the family of maximum rank
\(\rho\). The argument is valid in arbitrary characteristic,
including rank zero.

The product subspace
\[
                            S=A_t * B_t(P)
\]
therefore has dimension at most \(N+\rho\) and lies in K.
Use only its support \(I=\operatorname{supp} S\). Since \(a_0\)
has full support, \(I=\operatorname{supp}B_t(P)\) and the
restriction of \(B_t(P)\) to I still has dimension \(N-\rho\).

We bound the dimension loss on restricting \(A_t\) to I.
For the missing index set \(I^c\), the \(\beta_i(\cdot\otimes q(t))\)
rank is at most \(\rho\), because these forms vanish on P.
For **each** subset of term indices, choose t generic so
its \(\beta_i(\cdot\otimes q(t))\) rank is maximum over all
vectors in the two-dimensional lane space. This is possible
simultaneously for all the finitely many subsets, by nonvanishing
of selected rank minors on the affine chart of lines; including
the other chart cannot increase the generic maximum. Thus
the rank of those \(I^c\) forms in a lane \(q_0\) with
\(p(t)q_0=1\) is at most \(\rho\), too. Any physical row input
u whose \(A_t\) value is zero on I computes the entire
width-one restriction on \(v\otimes q_0\) using only these
rank-\(\rho\) right forms. If X is the union of active physical
rows of that left kernel, the right flattening on those inputs
has rank \(|\Gamma(X)|\): varying u activates each adjacent
column separately in its independent column output space.
Hence \(|\Gamma(X)|\le\rho\).

For affine incidences the second singular value of the
0–1 incidence matrix is \(\sqrt Q\): its row Gram matrix
is \(Q I+{\bf1}{\bf1}^{T}\) minus the Q all-ones blocks
for the parallel classes. Working with this real combinatorial
matrix (regardless of data characteristic), if \(|\Gamma(X)|=k\),
apply centered expander mixing to X and the \(N-k\)
non-neighbors. It yields
\[
             |X|(N-k)\le Qk(1-|X|/N)\le Qk .
\]
For \(k\le\rho\le N/4\), \(|X|=O(Q)\). We have proved
\(\dim(A_t|_I)\ge N-O(Q)\).

Apply [Mirandola–Zémor, Theorem 3.3 and Lemmas 2.7–2.10](https://arxiv.org/abs/1501.06419)
to the two spaces in the coordinate algebra on I (their
Kneser inequality is stated over any field). The stabilizer
\(\{z:zS\subset S\}\) has dimension
\[
             H\ \ge\ (N-O(Q))+(N-\rho)-(N+\rho)
                =N-2\rho-O(Q).                             \tag{5}
\]
Its idempotents give H disjoint nonempty coordinate blocks
\(I_\ell\) partitioning I, with
\(0\ne {\bf1}_{I_\ell}S\subset S\subset K\). In particular,
the original output factors \(W_i\), \(i\in I_\ell\),
are linearly dependent in every such block. This last fact
will be retained even if restricting inputs makes some blocks
identically zero.

## 3. Common partition and three lane tests

The families \(P(t,u_0,u_1)\), \(S(t,u_0,u_1)\) are rational
on a nonempty Gaussian-elimination chart of the irreducible
parameter space where the ranks are maximal. In particular
one can select bases by nonzero minors and use rational
matrix entries thereafter. On a further common nonempty
open locus, \(\operatorname{rank} S\), its support I, and
for **every** coordinate projection \(\pi_J\) the rank of
\([S,\pi_J S]\) are fixed at their generic values. There are
finitely many such tests. Consequently the collection with
\(\pi_J S\subset S\) is constant, and so is the stabilizer
partition (its indicator idempotents are precisely these
projections). All previous generic choices can be kept
on the same common open. This open has at least three
different values of t: exclude finitely many t-values by
an additional nonzero polynomial if necessary.

Choose three triples with distinct \(t_1,t_2,t_3\) in that
locus and the same blocks. Let
\(P_* = P_1\cap P_2\cap P_3\), of dimension \(n\ge N-3\rho\).
For a block \(I_\ell\), let \(T_\ell\) denote the partial
tensor obtained by summing just its original terms.
For every u and \(v\in P_*\), (5)'s actual invariant
projection gives
\[
                   T_\ell(u\otimes p(t_j),v\otimes q(t_j))=0
                   \quad (j=1,2,3).
\]
In the fixed original two lanes the LHS, as a function of t,
has polynomial coefficients
\(M_{01},\,M_{11}-M_{00},\,-M_{10}\), where
\(M_{ab}(u,v)\) are the four partial bilinear maps for
one pair of lanes. Three distinct roots force all
coefficients zero, including in char 2. Hence upon
restricting **both** right lanes to \(P_*\),
\[
                         T_\ell'=M_\ell\otimes I_2,         \tag{6}
\]
where the notation means a scalar physical bilinear map times
the ordinary same-lane two-term pairing, with shared output.
We do not infer (6) on right coordinates outside \(P_*\).

## 4. Robust dimension bound after output loss

Here is the bound needed after the restriction and block
deletions. Let \(P_*\) be **any** n-dimensional physical right
subspace. Let C' be the output image of \(T|_{B=P_*\otimes\mathbb
F^2}\), of dimension \(e'\). Further quotient C' by a
subspace H of dimension h. Then at Q at least 4,
\[
 R(T|_{P_*\otimes\mathbb F^2}\bmod H)
       \ \ge\ e'-h+2n-\frac hQ-\frac{h}{Q-1}.                \tag{7}
\]
Proof: use an arbitrary decomposition of this quotient and
generic lane normalization for it, with \(D_0\) invertible
and \(Q\) auxiliary row vectors neighborhood-independent.
Let U be wrong-lane \(P_*\). The kernel \(U_0\) of its B
encoding has dimension \(\le h/Q\). For if a scalar-coordinate
subspace \(U_0\) is killed, multiplying it by any left row
input in its matching lane has image inside H. This image,
before quotient, has dimension
\(\sum_a \dim\mathrm{pr}_{\Gamma(a)}U_0\) by using independently
one row at a time. Choose \(\dim U_0\) pivot physical right
coordinates having independent restrictions to \(U_0\); every
incident row counts those coordinates in its projected dimension.
Each has degree Q, so the sum is at least \(Q\dim U_0\).
This works for any \(P_*\), without a coordinate-basis assumption.
Hence \(J=D_0 Z(U)\) now has dimension at least \(n-h/Q\).

Use \(d=Q-1\) and the same single-lane skew map \(\Phi\) as in
the graph adapter. For a kernel input x and c, the commuting
calculation now says that the edge array with column-values
\(\sum_{i=1}^{d}u_i(a)x_{i,j}\) equals a columnwise multiple
of \(u_0(a)\) **modulo H**, not edgewise. The map from \(U^d\)
to full edge arrays modulo *all* columnwise multiples of
\(u_0\) is injective, by the Q independent neighborhood
vectors. Allowing H can enlarge the kernel in the x-projection
by at most h dimensions. At x=0 the c-kernel is exactly
\(\ker H_{\rm skew}\) as before. Thus with \(K=\ker W_{\rm quotient}\),
\[
 d n+\operatorname{rk} H_{\rm skew}-h
       \le \operatorname{rk} L+d\dim(K/J).
\]
Since \(d\ge3\), the ordinary skew bound makes
\(\operatorname{rk} H_{\rm skew}\ge\operatorname{rk}L\).
Therefore \(\dim(K/J)\ge n-h/d\). Add the output dimension
\(e'-h\) and the bound on J to obtain (7).
No normalization for *all* wrong inputs is assumed after quotient.

## 5. Slot accounting, including zero restricted blocks

Return to the original R-term decomposition and \(P_*\) from
§3. Choose exactly \(E-e'\) original terms whose output
factors are independent modulo C'. Quotient their span; C'
injects and those terms die. **Every active stabilizer block
retains at least one original term slot**, because its original
output factors are dependent by (5); one cannot have selected
all its indices in an independent set modulo C'. This statement
does not assume the surviving slot evaluates nonzero on \(P_*\).

After restricting B and the preceding quotient, each block
still has the form (6). Project its individual output factors
linearly onto its own actual output image \(C_\ell\), identity
on that image; this leaves its total tensor unchanged. Let
\(e_\ell=\dim C_\ell\), \(r_\ell\) the number of its surviving
term slots (count zero slots). If \(e_\ell=0\), \(r_\ell\ge1\).
Otherwise
\[
                            r_\ell-e_\ell\ge\sqrt{e_\ell}.  \tag{8}
\]
Indeed if its scalar physical map \(M_\ell\) has concise
input dimensions \(a_\ell,b_\ell\), then
\(e_\ell\le a_\ell b_\ell\). Restricting one input of
\(M_\ell\otimes I_2\) to lane zero loses the other input's
remaining \(b_\ell\) (or symmetrically \(a_\ell\)) directions
but not the output image. Apply the elementary rank-lift
quotient on that opposite input to charge
\(e_\ell+\max(a_\ell,b_\ell)\) rank. This proves (8)
independent of how terms cancel inside the block.

Call a block small when \(e_\ell\le Q^{4/3}\). There are
at most \(R/Q^{4/3}=O(Q^{5/3})\) large blocks, since
\(\sum r_\ell\le R\) and \(e_\ell\le r_\ell\). Quotient out
the span of the \(C_\ell\) of all small blocks, killing every
one of their projected terms. Although these images need not
be subspaces of C' individually, the additional quotient
restricts on C' with kernel H of dimension
\(h\le\sum_{\rm small}e_\ell\). On C' this is precisely
a quotient of the form (7); other output coordinates of
individual terms are irrelevant. Count first the \(E-e'\)
pivot kills, then the **disjoint surviving slots** of all small
blocks, then the remaining tensor's rank from (7). This gives
\[
\begin{aligned}
 R
 &\ge E+2n+\sum_{\ell\rm\ small}(r_\ell-e_\ell)
                           -(1/Q+1/(Q-1))\sum_{\ell\rm\ small}e_\ell\\
 &\ge E+2n+(1-O(Q^{-1/3}))(H-O(Q^{5/3})).
\end{aligned}
\]
In the last line, each zero-image block pays one, and for
\(0<e_\ell\le Q^{4/3}\) the loss to (8), as a fraction of
\(\sqrt{e_\ell}\), is \(O(Q^{-1/3})\). Only a lower bound
\(H\ge N-2\rho-O(Q)\) is needed; no upper bound \(H=O(N)\)
is presupposed. Thus, for \(\rho\le N/4\),
\[
                           R\ge E+3N-8\rho-O(Q^{5/3}).       \tag{9}
\]
This includes blocks that vanished entirely after restricting
the right variables; their original within-block output
dependence made it impossible to count all their slots as
independent rank-lift pivots.

Finally (4) gives \(R-E-2N\ge\rho-O(Q)\), and (9) gives
\(R-E-2N\ge N-8\rho-O(Q^{5/3})\). The larger of \(\rho\) and
\(N-8\rho\) is at least \(N/9\). The case \(\rho>N/4\)
was already stronger by (4). This proves the claimed
inequality subject to the above individual steps, and the
constants are independent of data characteristic.

## 6. Comparisons and audit targets

- The obvious dense restriction \(\langle Q,2,Q^2\rangle\)
  supplies \(E+2N+Q-3\) from Yang, not a positive fractional
  extra N. The earlier rank-only Koszul, matching/tape barriers
  and strict Sperner equality obstruction likewise do not
  produce (1). No exact-to-border step is justified here.
- The principal new interfaces are: (i) common stabilizer
  partition and lane-invariance after the three fixed tests;
  (ii) output quotient losing at most its own dimension in the
  skew x-kernel, not a factor of d; (iii) charging surviving
  original slots in a block that becomes zero on the restricted
  right space. Standard cited ingredients are the coordinate
  Kneser theorem and Yang's skew inequality. A current prior-art
  check must distinguish general dense \(\langle n,2,m\rangle\)
  lower bounds (which may be inherited) from this one-shot
  affine operator and graph-specific expansion.
