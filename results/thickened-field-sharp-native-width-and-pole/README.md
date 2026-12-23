# Sharp native width and pole for truncated multiplication over a field extension

Let \(K=\mathbb F_q\), \(E/K\) a field extension of degree \(d\ge2\),
and \(A_a=E[\epsilon]/(\epsilon^a)\), \(a\ge1\). For the product
of \(m\ge2\) independently held elements, the minimum native Laurent
width and the least maximum pole at that width are
\[
        r=ad+(m-1)(d-1),\qquad
        h=a-1+\sum_{j\ge0}\left\lfloor
                     \frac{r-1}{(q+1)q^j}\right\rfloor .
\]
The lower bounds are for arbitrary approximating tensors, with no
generic algebra, symmetry or exact-lift premise. The same result
holds over an infinite base with a finite monogenic field extension
(including inseparable ones), with the sum replaced by zero.
This is not an ordinary square matrix multiplication result.

The appendix proves the field cofactor laws used in the thickened argument. We write \(k=d-1\), \(D=ad\), \(r_1=mk+1\), and \(L_a=(a-1)d\), so \(r=L_a+r_1\).

## 1. Width and every saturated radical cut

Use the Frobenius pairing
\(\tau(xy)=[\epsilon^{a-1}]\lambda(xy)\), where
\(\lambda:E\to K\) is any nonzero linear functional.
It is nondegenerate: for nonzero \(x\) of \(\epsilon\)-order \(j\),
multiply by \(\epsilon^{a-1-j}y\) with \(\lambda(x_j y)\ne0\).
Pairing the output this way gives the symmetric
\((m+1)\)-linear target \(\tau(\prod_p x_p)\).
Normalize every factor in every slot to a primitive series,
with total slot valuation \(e_s\).

Assign \(k\) labels to each of \(m-1\) fixed legs.
Each primitive kernel has residue dimension at least
\(D-k>D-d=\dim\operatorname{rad} A_a\), so choose a
primitive vector with unit residue. The remaining matrix
slice has rank \(D\). This proves \(r\ge D+(m-1)k\);
if fewer than \((m-1)k\) slots were present, assign them all
using at most \(k\) per fixed leg and get the same contradiction.
At equality this also proves full spark in every bank:
choose any \(D\) labels and kill their complement in
\(m-1\) other legs, leaving their factors in a rank-\(D\)
matrix slice. Every smaller set is independent as well.

Next kill \(k\) labels in an arbitrary leg \(p\), leaving
its native kernel of dimension \(D-k\) as a slice space.
Assign \(k\) further disjoint labels to each of \(m-2\)
other legs, fixing primitive vectors of unit residue there.
Exactly \(D\) slots remain. The slice at a unit \(u\) of
the kernel has invertible residue; after normalization
by its inverse all generic matrix slices are simultaneously
diagonal over the Laurent field. Each normalized slice is
native. Its characteristic polynomial is monic over the
DVR, so its generic Laurent eigenvalues are native and
its residue characteristic polynomial splits over the base.
In the special algebra the normalized slice is similar to
multiplication by \(x/u\); it has split characteristic
polynomial exactly when the residue of \(x/u\) in \(E\)
belongs to \(K\). Consequently the special kernel is
\(u(K+\operatorname{rad}A_a)\) by equality of dimensions.
In particular it contains the radical. Every original
primitive reader therefore annihilates the radical in
residue: put its label in such a \(k\)-set.

More generally, kill \(td\) labels in one leg, \(1\le t<a\).
Its primitive kernel has rank \(D-td\).
For any primitive vector in this kernel, fix unit vectors
killing \(k\) disjoint labels at each of \(m-2\) other legs
as above. The budget of the residual matrix slice is
\((a-t)d+d-1\). A residue of order \(j<t\) would yield rank
\((a-j)d\), strictly greater. Thus the original kernel
reduces to exactly \(\epsilon^t A_a\), by dimension.
In particular, for a \(d\)-set of rows their saturated
span reduces to the annihilator of the radical. Projection
to the constant-coefficient \(E\)-leg is a native isomorphism
on that saturated span. It preserves all wedge valuations
of its subsets, including the full \(d\)-row wedge.

Restricting to the kernel of such a \(td\)-set in one
leg, and to coefficient representatives of \(A_{a-t}\)
in every other leg, gives a width-minimum tape for
\(A_{a-t}\). Choose the basis of the kernel lifting its
identification with \(\epsilon^t A_{a-t}\); the last
assertion then follows from the trace product mod the
parameter. Representatives in every uncontracted leg are
the fixed coefficients below degree \(a-t\), **independent
of the deleted labels and of the contracted leg**.
The readers in these uncontracted legs remain primitive,
because their residues were nonzero and annihilated the
radical. Only the contracted bank's restriction increases
individual slot valuations.

## 2. Simultaneous last-layer costs

For each fixed bank \(p\), let \(a_{p,s}(I)\) be the least
coefficient valuation of reader \(s\) on the split native
kernel of the labels in \(I\). Take \(|I|=L_a\) avoiding
\(s\). The previous section gives a minimum-width tape for
the field \(E\) itself, with all other banks on the fixed
constant-coefficient representatives. For each pair \(s,i\)
there is a deep deletion \(I\) avoiding both. Comparing any
two uncontracted banks through a common third contracted
bank, the distance conservation law of the field theorem
therefore gives **one** common primitive pair distance
\(\delta_{si}\) on the entire original palette projected
to its \(E\)-representatives.

In the field tape on the complement of \(I\), the common
last cofactor constant \(c_k\) is read by any \(k\)-set
and survivor at any uncontracted bank, from
\(f_s(J)-\sum_{j\in J}\delta_{sj}\). It is independent of
the deleted set: compare adjacent \(I,I'\) in the exchange
graph, leaving a common survivor and \(k\)-set, which exist
because \(mk\ge k+1\). It is also independent of the deep
bank by comparing on a common uncontracted bank.
Likewise the field tape's lower wedge constants for sizes
through \(d\) are independent of the deleted set or bank:
adjacent complements still have \(mk\ge d\) labels, so use
a common set of the needed size on an uncontracted bank.
It follows from §1 and the field wedge formula that in
each original native bank the \(d\)-row wedge valuation is
\[
                 \Omega_p(I_0)=\sum_{\{s,i\}\subset I_0}
                                     \delta_{si} + C_d,       \tag{1}
\]
where \(C_d\) is one common constant.

After restricting the deep bank by \(I\), slot \(s\) has
valuation \(e_s+a_{p,s}(I)\). The field single-survivor
identity implies
\[
 a_{p,s}(I)=C_s+\sum_{i\in I}\delta_{si},\qquad
 -e_s=C_s+\sum_{i\ne s}\delta_{si}+mc_k.                        \tag{2}
\]
Here \(C_s\) is independent of the deleted set and bank.
We next prove it independent of the surviving label as
well, by induction on \(a\). For \(a=1\) the deep set is
empty and \(C_s=0\).

Fix one bank \(p\) and delete any \(d\)-set \(I_0\).
The result is a width-minimum tape of length \(a-1\).
Its pair distances on the remaining labels are the original
\(\delta\): to calculate them choose a terminal field
restriction there leaving untouched a bank different from
\(p\) whose constant \(E\)-representative space is unchanged.
There are at least three banks to make this choice, and the
terminal deleted set can avoid any prescribed pair.
By induction the smaller tape's deepest constant \(C'\)
is uniform in its surviving label. It is also independent
of \(I_0\) for the fixed \(p\). For adjacent \(I_0,I'_0\)
evaluate this smaller constant by a deepest deletion \(J\)
in an originally uncontracted bank, avoiding the union
and a fixed survivor. The needed \((a-2)d\) labels exist
since their total with the union and survivor is at most
\(L_a+2\le r\). This projected bank is literally fixed as
described in §1, and its restricted valuation
\(a'_{s}(J)-\sum_{i\in J}\delta_{si}\) reads \(C'\).

Alternatively make this final deletion in the same bank
\(p\). The integral kernel inside its \(I_0\)-kernel is
exactly the primitive kernel of \(I_0\cup J\) in the original
bank. Its valuations differ by the extracted content
\(a_{p,s}(I_0)\), so (2) and the induction give
\[
                  a_{p,s}(I_0)=C_s-C'
                                     +\sum_{i\in I_0}\delta_{si}. \tag{3}
\]
For any \((d+1)\)-set \(I_0+s\),
\(\Omega_p(I_0+s)=\Omega_p(I_0)+a_{p,s}(I_0)\), as is
seen in a native basis of the saturated row span. Combine
(1) and (3), omitting different elements of the same
\((d+1)\)-set. All terms except \(C_s\) are independent of
the omitted label. This proves \(C_s=C_a\) common and
completes the induction.

Let \(b=\min_{\{s,i\}}\delta_{si}\), \(w=\delta-b\) off the
diagonal, and \(\widetilde C_a=C_a+L_a b\).
Use \(s\) in a smallest root class of \(w\). There are
at least \(d+1\) outsiders if \(a\ge2\), because \(r\ge3d-1\)
and the root is nontrivial. Choose \(I_0\) consisting of
\(d\) outsiders and leave one more outside. The new
palette still has pair minimum \(b\). By §1
\(a_{p,s}(I_0)\ge1\); (3) and induction now give
\(\widetilde C_a\ge\widetilde C_{a-1}+1\ge a-1\).
On a terminal field palette retaining any pair of distance
\(b\), the normalized field constants prove
\(c_k+kb\ge b\ge0\), by the nonnegative complementary
constant result in the field rigidity theorem.
We have obtained from (2) the useful full-palette bound
\[
                      -e_s\ \ge\ a-1+\sum_{i\ne s}w_{si}.     \tag{4}
\]

## 3. Global branching, even across different terminal palettes

Fix one original bank projected to its constant \(E\)
representatives. For any \(J\) of size \(d-2\), consider
the primitive two-dimensional kernel of \(J\) there.
For each pair \(s,i\notin J\) choose a terminal field tape
whose surviving labels contain \(J+s+i\), with a different
deep bank. This is possible since \(r_1\ge d\).
The two-dimensional restriction identity from the parent
field theorem applies to this *same* projected bank and
preserves the unshifted pair distance \(\delta_{si}\).
Thus the branching proof applies globally, not only
to the smaller individual field tapes: for \(r\ge q+d\)
there are at most \(q+1\) root children and \(q\) subsequent
children, also after removing a common stem. Largest-child
rounding and (4) yield the stated pole.

If \(r<q+d\) the sum in the result is at most one.
If it is one, \(r>q+1\). Every three labels survive in
some terminal palette, so by the inverse-residue-line
theorem in the same fixed projected bank their inverse
trace readers lie in a two-dimensional space. Thus the
global residue color count is at most \(q+1\). If \(b=0\),
some row sum in (4) is at least one; if \(b>0\), retain
the extra positive term \(m(c_k+kb)\ge mb\) from (2).
Either way the extra one is forced. Over an infinite
base the general argument through (4) gives \(a-1\).

## 4. Explicit matching symmetric trace interpolation

Use a primitive element \(\theta\) with monic irreducible
polynomial \(f\) and its homogeneous version
\(F(U,V)=V^d f(U/V)\). It is a unit at every primitive
base-field residue projective node. The argument works
over an infinite base even when \(f\) is inseparable:
the pairing uses a nonzero functional, not necessarily
the field trace.

Assume \(a\ge2\). Choose \(r\) distinct balanced projective
digit nodes \((u_i,v_i)\), with \(v_i\ne0\); at the
infinite residue chart the all-zero tail may be changed
by a single digit beyond all distinguishing depths.
Use any \(r\) distinct affine constants for an infinite base.
Put
\[
 D_i=\prod_{j\ne i}(u_i v_j-v_i u_j),\qquad
 P(X)=\prod_i(v_i X-u_i).
\]
The polynomial \(P\) is invertible modulo \(f^\ell\) in
the native ring for every \(\ell\ge1\): its residue is
coprime to \(f\), and multiplication has unit determinant
on the finite free quotient.
For a coefficient \(z_j\in E\) let \(L_i(z_j)\) evaluate
its homogeneous polynomial of degree \(d-1\) in the
power basis at \((u_i,v_i)\). Take the symmetric rank-one
slot at node \(i\) with output scalar
\[
 s^{-(a-1)}\frac{F(u_i,v_i)^{a-2}}{D_i}
\]
and at each of the \(m+1\) trace-paired legs the reader
\[
          \sum_{j=0}^{a-1}
             \left(\frac{s v_i^d}{F(u_i,v_i)}\right)^j L_i(z_j).
\]
Here \(s\) is the same native uniformizer that supplies
the digits and poles. In one trace leg additionally
multiply each coefficient by \(-P(\theta)\) before
encoding. This is a unit native matrix.
Each slot has pole precisely \(a-1+v(D_i)\) and the
balanced denominators have maximum \(H_q(r-1)\).

For verification dehomogenize at \(v_i\ne0\), setting
\(x_i=u_i/v_i\). A product of reader components in
total layer \(h\) has dehomogenized polynomial \(G\)
of degree at most \(n=(m+1)(d-1)\). Cancelling the
projective weights \(v_i^{r-2}\) (since
\(r-2=n+d(a-2)\)) leaves the summed coefficient
\(\sum_i f(x_i)^{a-2-h}G(x_i)/P'(x_i)\).
For \(h<a-1\) the numerator is a polynomial of
degree at most \(r-2\), so this sum is zero.
For \(h\ge a-1\), let \(\ell=h-a+2\);
the exact identity is
\[
 \sum_i \frac{G(x_i)}{P'(x_i)f(x_i)^\ell}
           =-[X^{d\ell-1}]\operatorname{rem}_{f^\ell}(G/P).
\]
Indeed put \(B=-\operatorname{rem}_{f^\ell}(G/P)\).
Interpolate the polynomial \((G+P B)/f^\ell\)
of degree at most \(r-1\); its leading coefficient is
\(\operatorname{lc}(P)[X^{d\ell-1}]B\), while interpolation
with the monic node polynomial multiplies the displayed
sum by the same \(\operatorname{lc}(P)\). This proves the
identity even if individual nodes have negative slope
valuation. Its right side is native for every higher
layer, by invertibility of \(P\) modulo \(f^\ell\).
The leading layer \(h=a-1\), with the unit correction in
one leg, is exactly \([X^{d-1}]G\) reduced modulo \(f\).
This nonzero functional gives the desired multiplication
after undoing its fixed nondegenerate pairing.

The fresh prior gate compared [Ganz's native and geometric
square-zero results](https://hexagonmath.org/pdf/2612.04058v1),
[Flavi–Obcowska–Seynnaeve on iterated multiplication and
smoothability](https://arxiv.org/abs/2606.23814),
[Ganesh–Koiran–Oliveira on approximation
order](https://arxiv.org/abs/2608.10179), and
[higher-arity Chudnovsky interpolation](https://arxiv.org/abs/2410.12383).
The Vandermonde and digit ingredients are classical.
The width/pole formula above addresses a nonsplit thickening
over the base field; it is not the geometric split smoothing
after adjoining the coefficient field.

## Appendix: kernel costs for the residue field

Here \(k=d-1\) and a minimum field tape has \(mk+1\) slots on \(m+1\) legs after pairing the output with any nondegenerate multiplicative functional. For \(a=1\) this width lower follows already by the unit contraction argument in §1. Every bank is full spark: killing \(d\) dependent readers in one mode, and \(k\) in each of \(m-1\) other modes, would leave zero for a restriction to nonzero field elements. In a split primitive kernel of \(I\) reader labels, let \(a_{p,s}(I)\) be the valuation of the restricted reader \(s\) in bank \(p\), and \(f_{p,s}(I)\) this valuation when \(|I|=k\).

Partition all \(mk\) nonsurvivor labels into \(m\) \(k\)-sets, one set in each of \(m\) distinct legs. Only \(s\) survives and the uncontracted leg sees a primitive functional, so its slot valuation satisfies \(-e_s=\sum f_{p,s}(I_p)\). Moving an intact \(k\)-set into the unused leg shows the \(f\)'s do not depend on the bank. More generally split one \(k\)-set into disjoint \(I,J\) of sizes \(j,k-j\), and move \(J\) to the unused leg. The two remaining free residue spaces have dimensions \(d-j\) and \(j+1\). Their restricted multiplicative pairing is nonzero (their dimensions sum to \(d+1\)), and has rank one since only \(s\) survives. Comparing contents gives
\[
 f_s(I\cup J)=a_{p,s}(I)+a_{u,s}(J)\quad (u\ne p).
\]
In particular a singleton restriction cost is the same in every bank (use a common third bank), and is the primitive two-reader wedge valuation, denoted \(\delta_{si}=\delta_{is}\). Exchanging one element in a \(k\)-set now gives \(f_s(I)=c_{s,k}+\sum_{i\in I}\delta_{si}\). Comparing two \(j\)-sets with a common disjoint complementary \((k-j)\)-set, possible since \(mk\ge k+j\), gives
\[
 a_{p,s}(I)=c_{s,j}+\sum_{i\in I}\delta_{si},\qquad c_{s,j}+c_{s,k-j}=c_{s,k}.
\]
Order the rows in a set \(I\), and write its least wedge coefficient valuation as \(\Omega_p(I)\). Then \(\Omega_p(I+s)-\Omega_p(I)=a_{p,s}(I)\), by using a basis of the saturated span of the \(I\)-rows. Adding two labels in opposite orders shows \(c_{s,j+1}-c_{s,j}\) is independent of \(s\); since \(c_{s,0}=0\), there are common \(c_j\). Hence the wedge formula is \(\Omega_p(I)=\sum_{\{s,i\}\subset I}\delta_{si}+\sum_{j<|I|}c_j\). The slot formula is \(-e_s=\sum_{i\ne s}\delta_{si}+mc_k\).

For a \(d-2\)-set \(J\), the singleton version of the move gives \(f_s(J+i)=a_{p,s}(J)+\delta_{si}\). Normalize the valuations in the two-dimensional \(J\)-kernel: its own pair distance is therefore the original \(\delta_{si}\). The root of the common distance tree has at most \(q+1\) colors even when there are not enough labels to keep \(q+2\) in the same \(J\)-test. To see this, identify a native residue reader in the untouched leg with a trace-dual ray \(\alpha_i\in E^\times/K^\times\). Let \(x_p(J+i)\) denote the residue line of the full primitive annihilator in the other leg, and \(b\in E^\times\) the product of the other fixed residue vectors. Before moving label \(i\), \(b x_p(J+i)\) is proportional to \(\alpha_s\). After moving it, the left null of the rank-one restricted pairing is both \(x_p(J+s)\) and \(b^{-1}\alpha_i\). It follows that \(x_p(J+i)/x_p(J+s)\) is the projective ratio \(\alpha_s/\alpha_i\). Thus the inverse reader rays at that bank, on the labels avoiding any \(J\), lie in one two-dimensional subspace up to common scaling. Every triple can avoid a \(J\), so all inverse rays span at most two dimensions and give at most \(q+1\) colors over \(\mathbf F_q\).

Put \(b=\min_{s\ne i}\delta_{si}\), \(w_{si}=\delta_{si}-b\), and \(c'_j=c_j+jb\). For a survivor in a smallest root class of \(w\), there are at least \(k\) outsiders; choosing any \(j\) of those as \(I\) proves \(c'_j\ge0\). Complementarity gives \(c'_k\ge c'_1=b\), also for \(k=1\). These identities give all the residue-field laws used in §§1–3. When \(a=1\), the upper is ordinary homogeneous Lagrange interpolation of the product of \(m\) power-basis polynomials at \(mk+1\) nodes, evaluated at the primitive field element. The \(q+1\) projective residue charts and \(q\) children per further digit give balanced denominator pole \(H_q(mk)\); over an infinite base distinct constant nodes incur zero. Every numerator is a unit since the primitive element is not a base-field residue point. The direct lower in §3 with \(C_1=0\) gives the same order.

Run `bash replay.sh` to check the file hashes and reproduce the exact coefficient ledger.
