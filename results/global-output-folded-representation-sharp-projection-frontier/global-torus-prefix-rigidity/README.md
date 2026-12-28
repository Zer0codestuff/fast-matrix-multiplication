# A stronger polynomial barrier for globally output-folded representation matrix multiplication, from one ordered torus and prefix rigidity

28 December 2026. **Theorem (exact leading bound).** Let \(a,b,c\ge1\). Suppose the ordinary multiplication of an \(a\)-by-\(b\) matrix and a \(b\)-by-\(c\) matrix is realized by a reduction to a finite family of square multiplication blocks of dimensions \(d_l\). The source computational primitive receives completely arbitrary and mutually independent full input blocks \(P_l,Q_l\in F^{d_l\times d_l}\); it is required to compute **only their globally folded result**
\[
 S((P_l)_l,(Q_l)_l)=\sum_l L_l(P_lQ_l)
\]
in one common output space \(F^{ac}\). Each \(L_l\) is arbitrary linear, and an implementation of \(S\) may fuse all computation across the blocks and all their shared output coordinates. The original reduction may subsequently feed encodings of the common original input to these independent source blocks. Require just one original input encoder to have the representation-style entry factorization
\[
B_{jk}\longmapsto W^{(l)}_{j}X^{(l)}_{k};
\]
the other original input's coefficient maps \(A_{ij}\mapsto U^{(l)}_{ij}\) may be jointly and arbitrarily linear, all these matrices being \(d_l\)-square. Exact correctness or correctness in a geometric/analytic border limit is permitted.

Let \(\omega_F\) be the true square matrix multiplication exponent over the field and put \(\alpha=\omega_F-2\in[0,1]\). Standard asymptotic spectral duality gives this unconditional inequality for the actual source tensor \(S\), in terms of the true square exponent:
\[
\widetilde R(S),\ \underline R(S),\ R(S)\ \ge ac\, b^{\alpha/(2+\alpha)}. \tag{1}
\]
The bound holds with leading constant one, including arbitrary overlap and oblique common-output decoders. In particular with the explicitly named [November 24, 2026 square asymptotic-rank theorem](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), \(\alpha=1/4\) and
\[
\widetilde R(S),\ \underline R(S),\ R(S)\ \ge ac\,b^{1/9},\quad
\text{formal work}(S)\ge ac\,b^{1/9}/2.                               \tag{2}
\]
For \(a=c=N,\ b=\lfloor\sqrt N\rfloor\) this is \(\Omega(N^{\,2+1/18})\).

The theorem covers any selected finite-dimensional representations of an arbitrary finite or infinite group in the ITCS 2025 separating-function framework, even if they are evaluated only to obtain the globally summed final separators on independent representation inputs. For full arbitrary-input finite group convolution over a nonmodular splitting field, these independent representations are its full Fourier input coordinates. We do not constrain an algorithm that evaluates the separator map only on its jointly encoded **restricted input domain**, STPP, arbitrary nonfactorized input encoders, modular group algebras outside this factorization, ordinary MM, or support rank.

The previous public [independent-output representation barrier, commit abb70b80](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/abb70b80) has stronger exponent \(2+1/16\) in the narrower model of independent per-block outputs. This new theorem treats a truly common output and is stronger than the initial shared-output \(2+1/112\) bound in our separate [output-projection-minimum companion](../sharp-projection-minimum/README.md). It needs no Li semidirect-sum or exact rectangular exponent theorem, just the square asymptotic-rank input. The sharp minimum across arbitrary output subspaces in that companion is a distinct result and remains unchanged.

## 0. Direct state of the art and dependencies

Cohn–Umans [2003](https://arxiv.org/abs/math/0307321) and Cohn–Kleinberg–Szegedy–Umans [2005](https://people.csail.mit.edu/virgi/6.890/papers/groupmatrix.pdf) use multiplication in the group algebra and group representations. The 2023 [matrix-group barrier](https://arxiv.org/abs/2204.03826) addresses the smallest nonlinear irreducible degree, not the common-output folded primitive. The primary [Finite matrix multiplication algorithms from infinite groups, ITCS 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol325-itcs2025/html/LIPIcs.ITCS.2025.18/LIPIcs.ITCS.2025.18.html), §2.1 Definition 2.1, Theorem 2.2 proof equations (2.1)–(2.3), and §2.2 Theorem 2.6, allow selected representations and both exact and border-separating functions. A separating function is an arbitrary linear combination of representation matrix entries. On independent representation inputs, computing those final separator values is precisely the globally folded source map here. Neither full representation products nor independently returned measurements need be materialized.

The earlier public [output-projection spectral coverage lemma and full-block reshuffle theorem, commit abb70b80](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/abb70b80) will be used explicitly and are recalled below with proofs for self-containment. The new ingredient is one *ordered global decoder torus* producing independent output projections with exact high-prefix ranks and coupling these to physical reshuffle rank on output quotients. The structural dependence on the true exponent \(\omega_F\) is unconditional; its numerical specialization uses the named November 24 square asymptotic-rank result, conditional as above.

Current 28 December arXiv/GitHub/2025–26 primary searches for globally shared-output/partial representation convolution lower bounds, shape-sensitive output projection, and critical rectangular group-theoretic barriers found no equal-scope folded source result. The direct ITCS 2025 and recent square exponent papers were checked. This is a bounded novelty check, not an absolute precedence assertion.

## 1. Global decoder torus exposes independent pivots without assuming independent outputs

Work first over an algebraically closed field (infinite). Let \(D=ac\), and denote the output image of \(L_l\) by \(O_l\subseteq F^D\), with rank \(q_l=\dim O_l\); zero blocks may be discarded. The global decoder is the linear map \(L=(L_1,\ldots,L_m)\) whose columns are all elementary block product entries. It has rank \(D\) under an exact target realization, because the target ordinary multiplication spans all outputs. In a border realization, use the generic coefficient field; rank \(<D\) would force every \(D\)-minor of the total output flattening of the target family to vanish, including its limit, contradicting ordinary multiplication. Thus its generic rank is also \(D\).

Reorder the selected blocks by **decreasing \(d_l\)**, aggregating ties. Enumerate the columns of \(L_l\) lexicographically by \((i,k)\), zero-based, giving weight \(w_{l,i,k}=v_l+d_l i+k\) with \(v_l=\sum_{l'<l}d_{l'}^2\). These weights are distinct globally, and increasing through this block order. Row-reduce the whole \(D\)-row matrix \(L\) to echelon with leftmost pivot 1 and every entry before its pivot zero. Now multiply each column by \(t^{w_{l,i,k}}\). Because
\[
t^{w_{l,i,k}}=t^{v_l+d_l i}t^k,
\]
this is an invertible row scaling of \(P_l\) and column scaling of \(Q_l\) for each block at \(t\ne0\); their inputs are independent in the target computational primitive. No assumption of separate outputs is needed. Multiply the row whose pivot has weight \(w_s\) by \(t^{-w_s}\), an invertible common output basis change for \(t\ne0\). The resulting decoder has polynomial entries with nonnegative exponents, and at \(t=0\) each output row is exactly its pivot coordinate in one block. Write \(p_l\) for the number of these global pivots in block \(l\); thus \(\sum_l p_l=D\).

Crucially, a basic literal echelon property gives **for every completed high-degree prefix** (including all ties at a chosen degree),
\[
\sum_{d_l\ge t_0} p_l
 =\operatorname{rank}\bigl[L_l:\ d_l\ge t_0\bigr]
 =\dim\bigl(\sum_{d_l\ge t_0} O_l\bigr).                               \tag{3}
\]
Here the t_0 threshold is a degree threshold, unrelated to the torus parameter. This holds because the pivots are precisely a greedy independent column basis of the global decoder in its declared order. Any prefix has its full column rank exposed.

The torus degeneration of the actual globally folded tensor \(S\) is a direct sum of per-block products projected to their \(p_l\) pivot coordinates. This is not a claim that the original sum was direct; it is a degeneration using **one common output echelon transform** and independent source input transformations. Let \(\phi\) be a common spectrum point maximizing square MM, with \(\phi(M_d)=d^{2+\alpha}\) for all \(d\) by padding between powers of two. Spectral monotonicity on this polynomial degeneration follows by interpolating tensor powers (linear degree per power). For the coordinate-projected square block in the limit,
\[
\phi(M_d|_E)\ge |E|d^\alpha.                                         \tag{4}
\]
Indeed the \(h\)th power selects \(|E|^h\) output positions out of \(d^{2h}\). Independent row and column permutations yield a covering by at most
\[
\left\lceil (d^{2h}/|E|^h)(2h\log d+1)\right\rceil
\]
copies, by elementary random-cover union bound. Assign each coordinate to its first covering copy and copy the common inputs into those blocks; after output restrictions undo permutations and sum the disjoint coordinate assignments. The complete square tensor is a restriction of that many copies. Applying the spectral rules and taking \(h\)th roots proves (4). This is the coordinate case of the public output projection coverage lemma. If \(p_l=0\) the corresponding block is absent; treat its contribution as zero.

Consequently, for \(R_*=\widetilde R(S)\),
\[
 R_*\ \ge\ \phi(S)\ \ge\ \sum_l p_l d_l^\alpha.                        \tag{5}
\]
Everything here concerns the actual globally folded **independent-input source** \(S\). We do not assume rank additivity of a general semidirect sum.

## 2. Actual first and second input flattenings of the common-output source

For each block \(l\), let \({\cal W}_l\subseteq F^{d_l\times d_l}\) be the \(q_l\)-dimensional span of its dual output coefficient matrices. Write \(r_l\) for the dimension of the combined column span of these matrices, and \(s_l\) for the dimension of their combined row span. Both are at most \(d_l\), and
\[
q_l\le r_l s_l\le d_l(r_l+s_l)/2=:f_l.                               \tag{6}
\]
The first inequality holds because all coefficient matrices lie in the tensor product of those two subspaces. The second follows from \(r_l,s_l\le d_l\).

For the first input flattening of a single block, the coordinate \(P_{ij}\) maps to \(\sum_{k,o} (\Lambda_o)_{ik}Q_{jk}\otimes e_o\), with \(\Lambda_o\) the decoder coefficient matrix for output o. For fixed j its rank as i varies is exactly \(r_l\), the rank of the concatenation of the coefficient-matrix columns. These images for the \(d_l\) different inner j have disjoint Q coordinate support. Therefore this flattening has rank \(d_l r_l\). The second input flattening similarly has rank \(d_l s_l\). For the entire globally folded \(S\), each first-input block's image lies in its own second input bank tensored with the common output space. The second input banks are independent, so their images are disjoint even though outputs are shared. Thus the first-input flattening ranks add *as ordinary matrix ranks*, giving \(\sum_l d_l r_l\); similarly the second yields \(\sum_l d_l s_l\). Tensor rank, border rank and asymptotic rank each dominate both flattening ranks. Averaging the two bounds gives
\[
 R_*\ge\sum_l f_l.                                                     \tag{7}
\]
This handles arbitrary oblique decoder images, including low-rank and scalar output measurements; it does not pretend any block has all \(d_l^2\) output directions or all input flattening ranks full.

## 3. Prefix cap on the physical reshuffle and the weighted inverse moment

For the factorized original reduction, write its one-block coefficients as \(U^{(l)}_{ij}, W^{(l)}_{j'}X^{(l)}_k\), and decoder \(L_l(M)_o=\sum_{p,q}\Lambda^{(l)}_{o,pq} M_{pq}\). Consider the same physical-index reshuffle of the complete coefficient tensor, row \((i,k,j)\), column \((o,j')\) for \(o=(i',k')\). In the desired ordinary multiplication it is identity of dimension \(Db\). Block l contributes
\[
H_l[(i,k,j),(o,j')]=\sum_{p,q,s,t} U^{(l)}_{ij}[p,s]X^{(l)}_k[t,q]
                                     W^{(l)}_{j'}[s,t]\Lambda^{(l)}_{o,pq}.
\]
All column-side vectors lie in \(O_l\otimes V_l\), where \(V_l\subseteq F^b\) is spanned by the \(d_l^2\) vectors \(j'\mapsto W^{(l)}_{j'}[s,t]\). Thus the reshuffle rank is at most \(q_l d_l^2\). This factorization uses only the one required original-input encoder and arbitrary linear maps elsewhere.

At any threshold degree \(t_0\), let \(H=\sum_{d_l\ge t_0}O_l\) be the high-block output span. Quotient the common target output space by \(H\). The resulting target reshuffle has rank exactly \(b(D-\dim H)\), since it is the ordinary identity on the outer pair times the inner identity wire, with an output quotient applied. High-degree terms disappear. The remaining low blocks each have reshuffle rank at most \(q_l d_l^2\), unchanged as an upper even after quotient. By (3) and (6) we obtain for *every completed increasing-degree prefix* L of the blocks,
\[
 b\sum_{l\in L}p_l
   =b(D-\dim H)
   \le \sum_{l\in L}q_l d_l^2
   \le \sum_{l\in L}f_l d_l^2.                                        \tag{8}
\]
The full prefix is included. This is stronger than merely having one sum of per-block caps without respecting the actual output image. For example, a small-degree block sharing all its output directions with higher-degree blocks gets no new global pivots apart from its rank increment.

For a border realization the high output span may itself vary and have a pole-dependent limiting basis. The quotient rank argument is valid without assuming that basis has a naive limit. Here is an equivalent rank formulation that directly handles the generic coefficient field. For generic parameter value, let the total reshuffle H_total map \(F^{Db}\) to \(F^D\otimes F^b\). Its image projected modulo the high subspace \(H\otimes F^b\) has dimension at most \(\sum_{\rm low}q_l d_l^2\), even if H_total is not yet exactly identity. Thus
\[
\operatorname{rank}(H_{\rm total})
 \le b\dim H+\sum_{\rm low}q_l d_l^2 .
\]
This rank bound holds over the coefficient field with \(\dim H\) and \(q_l\) their generic ranks. Matrix rank at most this number is closed. In the regular limit the total rank is \(Db\), proving (8) with generic ranks and generic decoder pivot counts, regardless of poles or cancellations of individual blocks. The actual source primitive for a parameterized border construction is measured over its coefficient field. All subsequent spectral conclusions apply over that field by the named theorem and ordinary scalar extension; no cost assertion for an exceptional specialization with different ranks.

Now collect equal degrees into groups \(v_1<\cdots<v_g\). For each j, set \(P_j=b\sum_{d_l\le v_j}p_l\) and \(F_j=\sum_{d_l\le v_j}d_l^2 f_l\). Equation (8) says \(P_j\le F_j\) for every j. Use discrete summation by parts with decreasing positive weights \(w_j=v_j^{-2}\):
\[
 b\sum_l p_l/d_l^2
  =w_g P_g+\sum_{j<g}(w_j-w_{j+1})P_j
  \le w_g F_g+\sum_{j<g}(w_j-w_{j+1})F_j
  =\sum_l f_l.
\]
Together with (7) this proves the second moment bound
\[
R_*\ge b\sum_l p_l d_l^{-2}.                                        \tag{9}
\]
The same pivots \(p_l\) appear in (5) and (9). This is why the ordering of the torus and use of actual high-span quotients matters; taking unrelated rank-maximizing subsets would not prove the joint bound.

If \(\alpha=0\), equation (5) already gives \(R_*\ge D\), proving (1). For positive \(\alpha\), normalize the nonnegative pivot counts by \(\pi_l=p_l/D\). Weighted Hölder (or Jensen for \(x\mapsto x^{-2/\alpha}\)) gives
\[
D=\sum_l p_l
 \le \left(\sum_l p_l d_l^\alpha\right)^{2/(2+\alpha)}
     \left(\sum_l p_l d_l^{-2}\right)^{\alpha/(2+\alpha)}
 \le R_*\,b^{-\alpha/(2+\alpha)} .
\]
This proves (1), with leading constant exactly one. For \(\alpha=1/4\) the Jensen form is simply \(\mathbb E_\pi d^{-2}\ge(\mathbb E_\pi d^{1/4})^{-8}\), giving \((R_*/D)^9\ge b\). No other recent tensor-theoretic input is needed.

## 4. Scope, constants and formal arithmetic

Asymptotic rank over a field equals that over its algebraic closure, by taking a finite-power decomposition over a finite extension and powering further; expanding in an extension basis incurs only a fixed factor before taking roots. The proof is recalled explicitly in [Alman–Conner–Michałek–Vassilevska Williams, 2612.05793v1 §2.3](https://hexagonmath.org/pdf/2612.05793v1). The named square theorem is over every field. Thus the geometric degeneration and spectral proof give the lower over any underlying field, including the coefficient field of a border construction. Since exact and geometric border rank dominate asymptotic rank, both satisfy (1). Formal circuits computing \(S\) over that field, including divisions at generic points, can be bilinearized retaining mixed coefficients of separate increments; each nonscalar product/division introduces at most two new bilinear products. Explicitly for division \(z=v/w\),
\[
z_{PQ}=(v_{PQ}-z_0w_{PQ}-z_P w_Q-z_Q w_P)/w_0 .
\]
Hence the formal work is at least half the actual rank of \(S\). At b=1 the bound (2) is simply the output dimension.

For critical \(a=c=N,b=\lfloor\sqrt N\rfloor\), equation (2) gives \(N^{2+1/18}\) up to constants. More generally if ordinary \(N\)-by-\(K\)-by-\(N\) multiplication is handled by separate actual coordinate-box computations with such folded source calls, let \(D_j=a_j c_j\), \(b_j\le K\). Our work lower per call is \(D_j b_j^{1/9}/2=(D_j b_j)b_j^{-8/9}/2\). Every elementary contribution is covered, so \(\sum D_j b_j\ge N^2K\), and total work is at least \(N^2 K^{1/9}/2\). For coordinate boxes this permits arbitrary overlap and dimensions. It does not assert arbitrary oblique cross-box encodings cost this much.

In the primary ITCS 2025 setup each selected representation yields encoders \(\rho(x_i)\rho(y_j)^{-1}\), \(\rho(y_j)\rho(z_k)^{-1}\), and the row of arbitrary common-output decoder is the corresponding separating function evaluated as a linear combination of representation product coefficients. This is exactly our hypothesis, including their parameterized border-separation construction. For a finite group over a nonmodular splitting field, arbitrary full group-ring inputs give independent representation blocks via the Wedderburn isomorphism; hence any such global output-linear convolution primitive is constrained by (2). For infinite groups or restricted supports the representation input domain may be correlated. The theorem does not force the independent source cost upon arbitrary algorithms that exploit those correlations, and it does not assert an ordinary MM exponent, central log-overhead improvement, or practical speed.

## Reproduction

Run `bash replay.sh` (Python 3 only). The script checks exact global echelon pivot counts on randomly oblique decoder families, literal coefficientwise torus compensation in independent block inputs, actual folded-source flatten ranks with shared outputs, exact quotient rank of the identity target, rank caps of total reshuffle and high-span quotients, literal correct target reductions with mixed-size square blocks and overlapping output images, and exact rational prefix summation-by-parts and integer Jensen controls. The unconditional dependence on the true square exponent uses standard spectral duality; the numerical specialization uses the named 2026 theorem. Neither is inferred from finite checkers.
