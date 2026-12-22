# Equality obstruction at the directed graph-mask substitution bound

**Scoped exact-rank result, not a notification candidate.** Let G
be a bipartite graph with n left vertices and E edges; assume
every left degree is at least two and its left neighborhoods
are pairwise incomparable under inclusion. Let \(T_{G,w}\)
be the width-w masked multiplication tensor, \(w\ge2\).
Over any field,
\[
                     R(T_{G,w})\ \ge\ E+(w-1)n+1 .        \tag{S}
\]
Apply the same argument to the transpose whenever its right
neighborhoods satisfy the condition. In particular for the
one-coordinate affine mask this gives \(Q^3+(w-1)Q^2+1\)
instead of the previously verified \(Q^3+(w-1)Q^2\).
It is an **exact** equality obstruction only: no border-rank
improvement, no positive asymptotic-area margin, and no
substantial criterion above the first extra product.
A C4-free left-regular graph with degree \(\ge2\) is one
application; C4-freeness is not required for (S).

## 1. Every pivot basis forces diagonal slice lifts

Write \(A=A_0\oplus U\), where \(A_0\) is the retained
lane-zero physical row space and
\(U=\bigoplus_{s=1}^{w-1} A_s\) comprises the other lanes.
Let a putative decomposition at rank \(\le E+\dim U\)
have left factors \((a_i,b_i)\in A_0\oplus U\) and right
factors \(v_i\in\bigoplus_{s=0}^{w-1} B_s\).
Conciseness in A (all left rows have edges) implies the
\(b_i\) span U. Choose **any** index basis I of U among
them. Define \(F:U\to A_0\) by \(F(b_i)=a_i\) for i in I,
and quotient by \(P(a,b)=a-F(b)\).
The pivot terms vanish. With respect to output dual edge
coordinates, the new output-slice space is exactly
\[
           \{[M,L_1M,\ldots,L_{w-1}M]:M\in S_G\},          \tag{S1}
\]
where \(L_s=-F|_{A_s}\) under the lane identifications
and \(S_G\) is the E-dimensional space of matrices
supported in G. The \(M\) block keeps its E independent
coordinates, so there are at least E nonpivot terms;
under the bound exactly E terms survive, and their A–B
dyads necessarily form a basis **within** (S1).
This is ordinary exact substitution; cf.
[Landsberg–Michałek on the different border substitution method](https://arxiv.org/abs/1608.07486).
We need equality in the exact dimensional count, not a
limit of rank-one-generated spaces.

A nonzero dyad in (S1) has left factor u and a nonzero
lane-zero right factor \(v_0\) (if M=0 then all other
blocks vanish). Its blocks force each \(L_s u=\lambda_s u\)
and \(v_s=\lambda_s v_0\). Fix a physical column j.
For each such dyad with \((v_0)_j\ne0\), its u lies in
\(D_j=\operatorname{span}\{e_i:(i,j)\in G\}\).
The column-j projection of \(S_G\) spans exactly \(D_j\),
so those u span \(D_j\); hence every \(L_s\) preserves
every \(D_j\). Therefore \((L_s)_{h,i}\ne0\) implies
that **every** neighbor of left i is a neighbor of
left h. By Sperner incomparability this implies h=i.
Thus all \(L_s\) are diagonal for every pivot basis I.

## 2. Basis exchanges contradict the original higher lanes

Use one basis I with dual basis \(\beta_\ell\in U^*\).
For a nonpivot j, put \(u_j=a_j-F(b_j)\ne0\).
If \(\beta_\ell(b_j)\ne0\), exchange pivot \(\ell\)
for j. The new lift is
\[
                   F'=F+\frac{u_j\otimes\beta_\ell}
                                     {\beta_\ell(b_j)} .
\]
This holds by checking both maps on the exchanged basis.
Because both lifts are diagonal on each lane, for every
nonzero lane component of \(\beta_\ell\) the rank-one
matrix \(u_j\otimes (\beta_\ell|_{A_s})\) is diagonal.
A nonzero rank-one diagonal matrix has only one diagonal
entry, so \(u_j\) is proportional to a physical row unit
\(e_h\), and \(\beta_\ell\) is supported on that very row
in all its lane components. For a fixed \(\ell\), h is
therefore the same for every nonpivot j with
\(\beta_\ell(b_j)\ne0\), though such j need not be unique.

Contract the **original** tensor on A by the form which
is zero on \(A_0\) and equals \(\beta_\ell\) on U.
Only pivot \(\ell\) and the nonpivots just described can
appear in that slice. If nonpivots appear, each has
projected left factor \(e_h\) up to scaling, hence from
(S1) its right components obey
\(v_s=(L_s)_{h,h} v_0\). Now map B to its last \(w-1\)
lanes by
\[
         (v_0,v_1,\ldots)\longmapsto
                    (v_s-(L_s)_{h,h}v_0)_{s=1}^{w-1}.
\]
It kills every such nonpivot and leaves at most the
one pivot dyad. The original slice had no \(B_0\) content,
so its rank is unchanged by this map. Its matrix rank is
at least \(\deg(h)\ge2\): in each physical column
neighboring h, a common nonzero lane coefficient vector
produces a separate rank-one incidence output, and these
columns and outputs are disjoint. Contradiction.
If no nonpivots appear, the slice already has at most
one pivot dyad, whereas choosing any physical row with
nonzero \(\beta_\ell\) coefficients and retaining only
its outputs gives its degree distinct nonzero columns.
This also contradicts rank one. This proves (S).

## 3. Exact controls and limit of this argument

`python3 replay_rr_graph_sperner_pivot.py` enumerates
all first lift matrices for C6 in F2/F3 and C8 in F2,
tests whether each full section is spanned by rank-one
dyads, and checks simultaneous ordered pairs via their
joint rank-one masks. The counts for single full-span
lifts are precisely \(p^n\) (all diagonal); for two
precisely \(p^{2n}\). In the non-Sperner complete 2×2
fixture over F3 thirty nondiagonal lifts have full span,
so dropping the graph hypothesis from this proof is
invalid. This is a finite audit of the slice inference,
not an exhaustive tensor-rank search.

With E+s residual terms, the individual remaining dyads
need no longer lie in (S1). Merely being able to choose
s generators outside (S1) does not make the other E terms
rank-one elements of it. Consequently the whole diagonal
and basis-exchange argument is presently an equality-only
one. Removing/quotienting the bad right factors can mix
all remaining coordinates through their physical pivot
columns; a proposed extension would have to prove actual
control of that mixing, not assume a rank-additive direct
sum. Repeated 2×2 matrices times length-two columns, with
the same matrix shared across columns, illustrate the
latter pitfall: ordinary Strassen can beat a sum of the
individual column flatten ranks.
