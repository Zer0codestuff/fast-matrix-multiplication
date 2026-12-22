# F397 — Boolean-port compilation gives geometric border-rank hardness in characteristic two

Let \(G\) be any simple graph with \(m\ge2\) vertices. Write \(T_G\) for the literal 0/1, scalar-width, multiway CW edge tensor of F394. There is a polynomial-time graph compiler \(\Gamma\), producing a simple graph with \(14m\) vertices and no isolated vertices, such that for **every** field \(K\) of characteristic two,
\[
 \underline R_K^{\mathrm{split}}(T_{\Gamma(G)})
 =\underline R_{\overline K}(T_{\Gamma(G)})
 =7m+\underline R_{\mathbb F_2}^{\mathrm{split}}(T_G).
 \tag{1}
\]
The output has every mode fully concise of dimension 3, and only degree-two two-site entries plus the usual unit corners. In particular **geometric border-rank decision is NP-hard** for these sparse-listed literal 0/1 tensors in characteristic two. It is NP-complete on the recognized compiler template with its descriptive graph/gadget labels, and over every fixed finite characteristic-two field the unrestricted sparse graph class has an NP certificate for **base-field split** border. We are not claiming NP membership for unrestricted geometric inputs, preservation of circle graph masks by \(\Gamma\), explicit dense array length complexity, ordinary rank, or dense MM hardness. The independent NP-hard source is F394 (Caprara/Traldi cycle-partition reduction). The new content here is enforcing binary choices **even over the algebraic closure**, so no finite-residue assumption is made in the target.

### 1. Scalar port calculus (arbitrary field)

Work with the scalar-width F383 objective, namely deleted vertices plus rank of a retained symmetric diagonal completion; add two to recover the tensor border. A port gadget has internal offdiagonal matrix A and an external weight vector u. Between two separate gadgets \(v,w\), prescribe the matrix \(c_{vw}u_vu_w^\top\). Choose survivors S in each gadget and its diagonal entries, writing \(L=A[S]+\operatorname{diag}\), \(u_S\) and local deletion count \(\delta\). If \(u_S=0\), the gadget pays \(\delta+\operatorname{rank}L\) and has no port. Otherwise, choose one vector p with \(u_S^\top p=1\) and take all other coordinates in \(U=\ker u_S^\top\). The external couplings touch only p. Eliminate a nondegenerate part of \(L|_U\) of rank r by congruence and keep its remaining radical directions:
* If the remaining connector from the radical to p is zero, these radical directions drop freely, leaving one effective surviving port with diagonal t and cost \(\delta+r\). For this exact local surviving matrix the rank of \(L+xu_Su_S^\top\) is r at \(x=t\) in characteristic two and \(r+1\) at all other x (adding x only changes the final scalar port entry).
* If the connector is nonzero, pivot on one such radical direction and p. The inverse of their 2×2 block has port/port entry zero, so the outside Schur complement is unchanged despite the port being removed. This is a suppressed port costing \(\delta+r+2\). Its local pencil \(L+xu_Su_S^\top\) has **constant rank** for all x. A port with \(u_S=0\) also trivially has constant rank.

Thus the global objective for any chosen local configurations is exactly the sum of these local costs plus the rank of the effective surviving-port matrix (entries \(c_{vw}\) offdiagonal, with chosen t on the diagonal). This remains true if some sites are deleted entirely inside a gadget. No indefinite/positive-definite assumption enters.

### 2. A seven-vertex Boolean gate with exact cost gap

Use indices 0,…,6, port \(u=(1,1,1,1,0,0,0)\), and internal edges
\[
           01,\ 04,\ 05,\ 13,\ 15,\ 24,\ 45,\ 56.
 \tag{2}
\]
There are no other offdiagonal ones. Call \(C\) the six-site core (drop 6), and \(C_5\) its five-site restriction \(0,\dots,4\). For the seven-site gadget in every char2 field the local costs obey:
\[
\begin{array}{c|c}
\text{effective state}&\text{minimum local cost or bound}\\
\hline
t=0,\ 1&3\\
t\notin\{0,1\}&\ge4\\
\text{suppressed}&5 .
\end{array}
\tag{3}
\]
In the proof we may embed K in its closure for the lower; all three relevant upper witnesses are binary. In particular arguments requiring two distinct nonbinary parameters do not exclude the base field \(\mathbb F_2\).

**Preferred and suppressed witnesses.** For t=0 retain \(\{0,2,3,6\}\) with zero diagonals, making the local form zero. For t=1 retain \(\{1,3,4,6\}\) and put diagonal one at 1 and 3: the local form is exactly \(u_Su_S^\top\), so internal rank zero. Both pay three deletions. To suppress for cost5 retain \(\{0,1,3,6\}\) with diagonal zero. There is a path \(0-1-3\) and an isolated site 6. Choose p the coordinate at 0 and share internal vectors \(e_1+e_0,e_3+e_0,e_6\). Their internal form is zero, but the connector from p to the first is 1. Hence rank2 removes the port, plus three deletions.

**Proper subsets of the six-site core at nonbinary t.** For any proper S\(\subsetneq[0,5]\), if \(t\notin\{0,1\}\) then
\[
    6-|S|+\operatorname{rank}\bigl(A[S]+t u_Su_S^\top+\operatorname{diag}\bigr)\ge4.
 \tag{4}
\]
For \(|S|\le2\) trivial; for \(|S|=3\) there is a nonzero edge because the four port indices form a complete nonzero offdiagonal group at such t, and the two nonport sites 4,5 are adjacent. For \(|S|=4\), rank one is impossible if S is mixed: with three port indices a nonport site has at least one present and one absent incidence among them, while with two port indices and both 4,5 all four rows are nonzero and some cross incidence is absent (4,5 have just one common port neighbor). Rank-one symmetric matrices cannot have a missing pairing between nonzero rows. With all four port indices the rank-one identities would equate \((t+1)t\) and \(t^2\), impossible. For each five-set take the indicated disjoint row/column pivot (each determinant 1) and the residual Schur entries (row, column). Coefficients \(a,b,c,d,e,f\) below refer to the **shifted** diagonal entries of \(A+tuu^\top+\operatorname{diag}\).
\[
\begin{array}{c|c|c|l}
S&R&C&\text{Schur entries certifying rank}>2\\
01234&02&14&(1,3)=t+1\\
01235&01&35&(3,2)=t\\
01245&01&45&(4,2)=t+1\\
01345&01&35&(3,4)=d,\ (3,0)=(t+a+1)d+t\\
02345&02&45&(3,0)=t\\
12345&12&45&(3,1)=t+1 .
\end{array}
\]
This proves (4) over any characteristic-two extension.

**All six core sites.** At \(t\ne0\) the cut with \(R=(0,1,3)\), \(C=(2,4,5)\) of the shifted matrix is
\(\begin{psmallmatrix}t&1&1\\t&0&1\\t&0&0\end{psmallmatrix}\), determinant t. Thus for a rank-three completion the three columns C span its image, and restriction to R is injective on that image. In particular \(e_5\) is not in the image. When the added leaf 6 is retained with the core, its linking column is \(e_5\) (unshifted since \(u_6=0\)); it forces total rank at least 4 for \(t\notin\{0,1\}\). If leaf 6 is deleted, it costs one and the core cut already gives 3; if some core site is deleted, (4) suffices regardless of the leaf. This proves unconditional seven-site pencil lower \(\delta+\operatorname{rank}(L+tuu^\top)\ge4\) for every nonbinary t, hence retained nonbinary cost \(\ge4\). All retained costs are at least 3, since changing t to a nonbinary shift can raise rank by at most one.

**Suppression needs five.** First the six-site core alone has suppressed cost at least 4: proper subsets follow from (4) and constancy of the pencil rank. For full core, let unshifted diagonal entries be \(a_0,\dots,f_0\). A constant rank≤3 pencil would have zero Schur residuals at every nonbinary t. With the cut above, multiplying each Schur entry by t, entries \((2,0),(2,1),(4,0)\) are
\[
    t(a+c+1),\qquad tb+tc+t+c,\qquad t^2 e+ta e+te+t.
\]
Use \(a=a_0+t,\ b=b_0+t,\ c=c_0+t,\ e=e_0\). The first gives \(a_0+c_0=1\). The second gives \(t(b_0+c_0)+c_0=0\) at two or more distinct t, forcing \(b_0=c_0=0\). Then \(a_0=1\) and the third reduces to the nonzero t. Thus suppressing the core cannot cost ≤3.

For the restriction \(C_5\), the suppressed cost is at least 4 as well (relative to its own five sites). If no nonzero port survives, at most site 4 survives. If at most three sites survive with a nonzero port, \(\delta+2\ge4\). For four survivors suppression cost≤3 would require internal rank zero. Choosing the first surviving port as pivot coordinate and \(e_j+u_j e_i\) for internal directions, see the following forced nonzero entries or incompatible pair of entries (here x is the unshifted pivot diagonal):
\[
\begin{array}{c|c}
S&\text{offdiagonal entries of internal form}\\
0123 & x+1,\ x\\
0124 & B_{14}=1\\
0134 & B_{14}=1\\
0234 & B_{34}=1\\
1234 & B_{24}=1 .
\end{array}
\]
For all five sites, choose port at 0 and label internal rows 1,2,3,4. A suppressed cost≤3 would need internal rank≤1. But \(B_{14}=B_{34}=1\), \(B_{24}=0\) force row 2 zero in a rank-one symmetric matrix, while \(B_{12}=x+1\) and \(B_{23}=x\) cannot both vanish.

Now handle the leaf 6. Deleting it spends one plus the core suppressed cost ≥4. With nonzero diagonal it is an internal pivot of cost one and changes only the free diagonal at 5, giving the same lower by reduction (even if 5 is absent). If its diagonal is zero and 5 survives, the two nonport vertices 5,6 pivot with cost two and do not change the remaining form, since their scalar 5/5 inverse entry is zero. Apply the suppressed lower of \(C_5\). If instead 5 was deleted, leaf 6 is isolated and the cost is at least one plus the \(C_5\) suppressed lower. This finishes (3).

### 3. Two simple compilers and exact rank transfer

Replace every vertex of a graph H by the seven-site gadget, with all across-gadget edges as prescribed by \(c_{vw}=A_H(v,w)\) and the binary external mask u. By the exact local reduction, take any configuration. Each retained nonbinary port can be changed to 0 saving at least one local unit, while the rank of the effective matrix increases by at most one (one diagonal change). Each suppressed port can be reinserted with binary diagonal 0 saving at least two local units, while the rank increases by at most two (one row and column). Thus it is optimal to take all effective ports retained with binary diagonals, cost exactly
\[
        3|V(H)|+\min_{D\text{ binary diagonal}}\operatorname{rank}_{\mathbb F_2}(A_H+D).
 \tag{5}
\]
The minimizing completion is over the base field itself as the two retained witnesses are binary. There is no need to realize a nonbinary balancing direction in an optimal graph completion.

Before this replacement, turn \(G\) into \(H\) by attaching one fresh pendant leaf to every vertex. In minimizing the full binary-diagonal rank of H, each leaf diagonal 1 can be eliminated, paying one and freely shifting its center diagonal; each leaf diagonal 0 pivots with its center, paying two and eliminating both. The latter pivot has zero inverse entry at center/center, so it leaves other offdiagonal pairs untouched. Therefore exactly
\[
   \min_{D\text{ binary}}\operatorname{rank}(A_H+D)
   = m+\min_{S,D_S}\bigl(m-|S|+\operatorname{rank}(A_G[S]+D_S)\bigr).
\]
Use \(|V(H)|=2m\), add the two F383 corners, and obtain (1). All local graphs in (2) have no isolated vertices, so every final mode is concise independently of G. The compiler takes polynomial time in the sparse description; no operation constructs the dense \(3^{14m}\)-entry array. By (1) the known NP decision certificate of F394 suffices on this template, while for arbitrary fixed finite K a retained set and K-diagonal list give NP membership via F383.

Reproduce via python3 f397-replay/verify_booleangate_geometric_char2_compiler.py: symbolic 5-/6-site pivots and minors, all 2,187 binary and 78,125 F4 seven-site states, 98 pendant/integrated completion fixtures, and exact F8 counterexample for the bare six-site gadget. The primary graph-hardness and circuit-nullity sources are in F394. The extra leaf is essential: the bare six-site gadget gates 0/1 over F4 but can admit nonbinary effective values in larger extensions; the lower here uses explicit incompatibility with its unit \(e_5\) linking column and not extrapolation from that small-field search. No publication or novelty claim for general geometric tensor complexity.

