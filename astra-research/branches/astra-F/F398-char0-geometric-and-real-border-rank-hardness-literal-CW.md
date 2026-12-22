# F398 — Literal sparse CW border-rank hardness in characteristic zero (including real Euclidean)

**Computing geometric border rank over characteristic zero, or real Euclidean border rank over \(\mathbb R\), is NP-hard for sparse-listed 0/1 weight-two CW edge tensors with variable arity, every mode concise of dimension 3.** Identical outputs certify the same two consecutive rank values in every characteristic-zero field, both base-field split Laurent and geometric. The reduction can be checked on the recognizable template via an ordinary Boolean SUBSET SUM certificate. No NP membership claim for general geometric inputs, no dense-array encoding claim, and no implication for trilinear or dense matrix multiplication rank.

There are two distinct steps: the F397 seven-site gate is in fact valid **in any characteristic**; then a binary matrix with selected diagonal variables encodes equality of a subset of integer squares. Use F383 to transfer exact minimum diagonal-completion objectives into border rank.

### 1. The seven-site Boolean and two-site zero gates over every field

Use the F397 port calculus, now with local pencil \(L-tuu^\top\). A retained t-port has minimum local cost 3 for t=0 or 1, costs ≥4 at other t, and a suppressed port costs ≥5. These bounds are valid over any field by proving the lower over its infinite algebraic closure, and the retained optimal witnesses are binary. Here are all changes/checks required to verify this outside characteristic two.

The seven labels, edges \(01,04,05,13,15,24,45,56\), and \(u=(1,1,1,1,0,0,0)\) are unchanged. For permitted states use the original witnesses at 0 and 1; for suppression retain \(0,1,3,6\) with diagonal 2 at vertex 1 and zeros elsewhere. In \(U=\ker u^\top\) take \(e_1-e_0,e_3-e_0,e_6\), yielding zero internal form and a nonzero connector as in characteristic two. Diagonal 2 is a witness value, **not** a coefficient of the produced tensor.

**Nonbinary retained t.** In the six-site core, the proper sets of ≤4 vertices obey the F397 bound: distinct-port entries \(-t,1-t\) are nonzero and the same rank-one support argument works, with the all-port four-cycle products differing by t up to sign. On the six original five-sets, using the same ordered disjoint pivots, list the pivot determinants and the following augmented minors (entries of Schur residual times determinant):
\[
\begin{array}{c|c|c|r|l}
S&R&C&\det&\text{selected minors}\\
01234&02&14&1&(1,3)=1-t\\
01235&01&35&-1&(3,2)=t\\
01245&01&45&1&(4,2)=t+1\\
01345&01&35&-1&(3,4)=-d,\ (3,0)=(1-t-a)d+t\\
02345&02&45&-1&(3,0)=t\\
12345&12&45&-1&(3,2)=t .
\end{array}
\]
Here \(a,b,c,d,e,f\) are **shifted** diagonal entries. The only possible exception for t outside 0,1 is t=-1 and \(S=01245\). If its rank is 2, the pivot columns C span its image and restriction to R is injective there, so \(e_5\) (zero on R) lies outside the image. Adding leaf 6 adds this outside column; deleting leaf 6 pays the additional deletion instead. Either way cost ≥4. For six retained core sites and t≠0 the \(013\)-by-\(245\) cut is \(\begin{psmallmatrix}-t&1&1\\-t&0&1\\-t&0&0\end{psmallmatrix}\), determinant \(-t\). At core rank3, leaf 6 again supplies the linking column \(e_5\) outside the image (its three pivot-row coordinates are zero), or deleting it pays one. The local pencil thus has \(\delta+\operatorname{rank}\ge4\) for every nonbinary t. Any retained cost below 3 at 0 or 1 would contradict this by a single diagonal shift of rank at most one.

**Suppression.** The six-site core alone costs ≥4 to suppress. For proper sets choose t outside \(0,1,-1\) in the infinite closure and use the same minors, as suppression makes pencil rank constant. For a full constant-rank≤3 core, the three augmented minors \((2,0),(2,1),(4,0)\) on the displayed cut are
\[
  t(2t+a+c-1),\quad -tb+tc+t-c,\quad t^2 e+ta e-te+t .
\]
Substitute \(a=a_0-t,\ b=b_0-t,\ c=c_0-t,\ e=e_0\). Vanishing for all nonzero t first gives \(a_0+c_0=1\), then \(c_0=0,\ b_0=2\), and the last reduces to the nonzero t. In the 5-site restriction \(0,\dots,4\), the same internal restriction from F397 has forced entries \(x-1,x\) or \(\pm1\) for four survivors. For all five survivors, \(B_{14}=B_{34}=-1,\ B_{24}=0,\ B_{12}=x-1,\ B_{23}=x\), incompatible with internal rank≤1. Thus this restriction costs at least 4 to suppress (sets with at most three survivors pay at least two deletions plus a 2-pivot unless no port survives, when they pay ≥4 deletions). The four leaf cases from F397 then yield ≥5: delete the leaf; pivot on its nonzero diagonal; zero-diagonal paired pivot with site5; or site5 absent so the zero-diagonal leaf is isolated. The only pivot correction is a free diagonal or zero. This proves the claimed all-field gate.

A **zero gate** uses two sites, no internal edge, and port u=(1,1). Retaining t=0 costs zero (zero local matrix). Any other retained t costs at least one, since if both sites survive the shifted offdiagonal is \(-t\ne0\), and otherwise there is already a deletion. Suppressing costs at least two (two deletions or a radical-port pivot). Thus in the exact F383 objective, the zero gate can be treated as a single port with prescribed zero diagonal *without* changing the optimum: change nonzero retained t to 0 saving at least one while rank rises by at most one; replace a suppressed port with retained zero saving at least two while rank rises by at most two. The same replacement with the seven-site gate restricts Boolean ports to diagonals \(0,1\) at baseline local cost 3. Inter-gadget pairs are literal complete copies of the given binary edge mask through u—no negative target entry. The reduced optimizing matrix has all ports retained; this is a constructive, exact minimum, not a local deletion heuristic.

### 2. A Boolean-diagonal matrix with one scalar Schur rank

Take standard binary-encoded SUBSET SUM with nonnegative integers; use its exact-cardinality version by adding as many dummy zero items as original items and requiring original item count total selections. Write \(a_i\) for the item weights after padding, L for target and k for required number of selected items. Handle the trivial out-of-range target separately. Let \(Q=4^h-1\ge\sum_i a_i^2\) and choose \(B>2\sum_i a_i+2Q+1\). Create the square weights \((B+a_i)^2\) and three copies of each \(4^j\), \(0\le j<h\). Set
\[
                            T=kB^2+2BL+Q .
\]
All generated weights are positive squares. For any chosen subset, the \(B^2\) digit counts selected original/dummy items, the \(2B\) component gives the sum of their a_i, and the remaining number is at most \(2Q<B\); moreover the full remainder below \(B^2\) is strictly smaller than \(B^2\). Thus equality to T forces exactly the indicated count and sum. Conversely fill the remaining low digit \(Q-\sum_{\rm selected}a_i^2\) by its base-four digits using the slack copies; it is in \([0,Q]\). This is an exact polynomial-sized reduction to subset sum with square weights \(b_i^2\).

Now make coordinates \(w_j\) by an ordered sequence of unit-pivot **binary** linear equations, with one seed coordinate normalized to 1. A negation uses \(w_{\rm new}+w_{\rm old}=0\). A sum of two distinct earlier coordinates uses \(w_{\rm new}+w_a+w_b=0\) then negation; copy via two negations when adding the same coordinate, or when a desired output must have its own distinct slot. Hence any required signed integer coefficient of the seed can be built in a number of slots polynomial in its bit length, with every new constraint having one fresh coordinate coefficient 1. Let U have these 0/1 constraints as columns so that \(U^\top w=0\). On D_s constructed slots, U has D_s−1 columns and full column rank, and its left kernel is exactly \(Kw\), \(w_{\rm seed}=1\).

Include a distinct output slot of w value \(2b_i\) for each square weight: its diagonal x_i is Boolean. Other slots have fixed diagonal zero, as do the right-side constraint slots to be used below. Write \(2T=\sum_j c_j 4^j\) in base four. For each digit c_j create \(c_j\) distinct pairs of output slots with w-values \(2^j,-2^j\), and put one literal undirected edge between members of each pair. The resulting auxiliary symmetric binary offdiagonal matrix L satisfies \(w^\top Lw=-4T\), irrespective of other w coordinates. Also \(w^\top\operatorname{diag}(x)w=4\sum_i x_i b_i^2\), since all uncontrolled slots have prescribed diagonal zero.

The effective symmetric problem is
\[
     \mathcal M(x)=
       \begin{pmatrix}L+\operatorname{diag}(x)&U\\U^\top&0\end{pmatrix}.
\]
It has literal offdiagonal 0/1 entries. Change left coordinates so that U becomes \(\binom{I}{0}\) and the last left basis vector is w. The first \(2(D_s-1)\) directions form the invertible hyperbolic-style block \(\begin{psmallmatrix}K&I\\I&0\end{psmallmatrix}\). Its inverse has the first-first block zero, so it leaves the final scalar \(w^\top(L+\operatorname{diag}(x))w\) unchanged on taking the Schur complement. Consequently the minimum over Boolean diagonals is \(2(D_s-1)\) if the original instance is YES and \(2(D_s-1)+1\) otherwise, in any characteristic-zero field. The integer 4 and equality of encoded integer sums are the only characteristic-zero usage in this rank decoding.

### 3. Sparse tensor compiler, exact gap and scope

Replace every coordinate of \(\mathcal M(x)\) with the seven-site Boolean or two-site zero port gate, respectively, and connect external masks according to its offdiagonal literal 0/1 edges. If b is the number of square-weight variables, the exact minimized F383 cost adds \(3b\) to the above \(\mathcal M(x)\) optimum; rank adds the two common corners. The output graph has polynomially many sites with every physical site nonisolated: seven-site gadgets already have internal incidence, while any two-site zero gadget has both port coordinates used and its original coordinate participates in at least one literal constraint edge. Thus each tensor mode is concise of dimension 3. The rank threshold is \(3b+2D_s\), and the two outcomes differ by exactly one. All arithmetic witnesses for the optimum are rational in the YES case, and the argument establishes the same number over real Euclidean and complex geometric closures, not only over a supplied rational tape.

This is a sparse-output, variable-arity reduction, neither a matrix multiplication rank algorithm nor a bound for unrestricted dense-input size. Primary prior for the source NP-hardness is standard SUBSET SUM (e.g. [Karp 1972's KNAPSACK equality problem](https://doi.org/10.1007/978-1-4684-2001-2_9)); the square conversion is proved here. The restriction to literal binary degree-two support and dimension-three modes is the delta, not a claim that tensor-rank or general geometric-completion hardness was previously unknown.

### Replay and matched prior

Run python3 f398-replay/verify_char0_literal_border_rank_compiler.py: ten exact integer Schur entries, 16,384 F3 port states, 66 square-subset cases with 14,640 Boolean subsets, 66 unit-pivot configurations, and nine full sparse rational rank replays (50 YES and 16 NO source outcomes).

Exact border-rank NP-hardness in broader trilinear formats is already known: Ganz, [Complex Tensor Border Rank Is NP-Hard](https://hexagonmath.org/pdf/2612.02001v1) and [Minimal Border Rank of Concise Tensors Is NP-Hard in Every Characteristic](https://hexagonmath.org/pdf/2612.04058v1). Our instance arity grows as a sparse encoding while each local dimension stays three, and our reduction also computes split and real Euclidean ranks. Exact decision in the broader sense is not a novelty claim.
