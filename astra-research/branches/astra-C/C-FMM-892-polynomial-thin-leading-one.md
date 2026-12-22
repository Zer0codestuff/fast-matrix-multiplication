# C892 · Polynomial thin width at optimal leading product count, via two codes

**Candidate theorem with proof; request independent audit before a novelty claim.** Let \(H_2\) be binary entropy. For every fixed \(0<\alpha<(1-H_2(1/6))/12 \approx 0.02916\), uniformly for integer \(1\le w\le N^\alpha\), ordinary dense \((N\times w)(w\times N)\) has an explicit exact signed-ternary bilinear circuit with \(N^2+o(N^2)\) ordered data products over every associative unital ring. In fact the additive excess in the product count is \(O_\alpha(N^{2-\eta})\) for some \(\eta>0\). There is no data division, interpolation, commutativity, field-size restriction, or border passage. This is a **multiplicative count**; it is not a claim about all arithmetic operations, actual runtime, or a full-square exponent.

The construction imports B's principle of an error bank for private matching packets, but replaces both the width-two tape and the dense field-grid. The key distinction from a single-block zero bank is to require *many* zero blocks, then use a constant-distance binary code to force them in every crossing. A second, unrelated affine-function code assigns lanes inside each matching.

## 1. Multilane matching tape: \(k+(w-1)m\) paid products, \(k=m^2\)

For \(k\) distinct rows \(L_i\) and \(k\) distinct columns \(Q_i\), wish to output the \(k\) matching products \(d_i=\sum_{\ell=1}^w A_{i,\ell}B_{i,\ell}\). Assume \(2\le w\le m+1\), with \(m\) a prime power. Enumerate the degree ≤1 functions \(z\mapsto a z+b\) over the **label** field \(\mathbb F_m\); assign these \(m^2\) functions bijectively to the matching positions. Name \(w-1\) different argument labels \(\xi_\ell\). Write \(c_i(\ell)\) for the value of position i's function at \(\xi_\ell\); distinct positions agree in at most one axis \(\ell\). In this argument \(\mathbb F_m\) is a combinatorial label field and never acts on input data.

For each \((\ell,v)\) take a shared gate
\[
  U_{\ell,v}V_{\ell,v}
  =\left(\sum_{j:\,c_j(\ell)=v}A_{j,\ell}\right)
   \left(\sum_{j:\,c_j(\ell)=v}B_{j,\ell}\right).
\]
For \(j\ne i\) which agrees with \(i\) at some \(\ell\), write \(p_i(j)=\ell\); if there is no agreement omit the term. Take one private product for output \(i\):
\[
 P_i=\left(A_{i,w}+\sum_{j\ne i:\,p_i(j)\text{ defined}} A_{j,p_i(j)}\right)
     \left(-B_{i,w}+\sum_{j\ne i:\,p_i(j)\text{ defined}} B_{j,p_i(j)}\right).
\]
Start that output with \(\sum_{\ell=1}^{w-1}U_{\ell,c_i(\ell)}V_{\ell,c_i(\ell)}-P_i\). At position \(i\) the shared gates supply lanes 1 through \(w-1\) and the private gate supplies lane \(w\), with positive sign. For any other diagonal position \(j\), if a lane agrees, its sole shared diagonal \(A_{j,\ell}B_{j,\ell}\) cancels the sole private diagonal; otherwise both are absent. Thus every error is on a pair \((L_j,Q_h)\) with \(j\ne h\). Each error is an ordered monomial in a row lane and column lane.

**Ternary coefficients after grouping:** for \(j\ne h\), a shared correction monomial can be present at most once, since \(j,h\) agree in at most one axis, and its coefficient is +1. One private correction monomial can also be present. If both refer to the same lanes, neither \(j\) nor \(h\) equals \(i\) (the private lane there is \(w\)) and \(p_i(j)=p_i(h)\) is precisely the shared lane. Their signs then cancel, not add. A private monomial involving \(i\) on the B-side can have the other sign, but its lane \(w\) cannot be from a shared gate. Hence the final coefficient of every ordered error monomial belongs to \(\{-1,0,1\}\). A row or column data coordinate occurs at most once in each linear factor; all gates and decoding coefficients are signed ternary.

Compute at most \(w^2\) ordinary bank products for each ordered physical cross-pair \((L_j,Q_h)\), one per pair of lanes. These are literal products of the input entries, independent of how any matching enumerates or labels its positions. Thus across any family of matchings with **globally disjoint desired outputs** the same physical pair's bank is computed once; each output belongs to one matching and may add/subtract that bank monomial only once. The leading cost per matching is \(k+(w-1)m\). This argument does not assert a free-standing rank bound for \(k\) isolated dot products: all cross errors are billed.

## 2. A small dense physical bank from a high-distance binary linear code

Fix positive integers \(L,D\), and let \(G=(\mathbb F_2^D)^L\) have size \(N_0=2^{DL}\). Row and column labels are both \(G\); desired pair \((a,b)\) has difference \(t=b+a\). Fix a binary linear code \(C\le\mathbb F_2^L\), of even dimension \(d\) and minimum weight at least \(s\). Set \(k=2^d=m^2\) with \(m=2^{d/2}\). Let \(S\subset G\) be the labels having at least \(s\) **zero blocks** (a block consists of D bits). For every \(t\), produce a subgroup \(H_t\le G\) of size \(k\) such that
\[
                 t+(H_t\setminus\{0\})\subset S.
\]
- If \(t\notin S\), define \(H_t=\{(\lambda_1t_1,\ldots,\lambda_Lt_L):\lambda\in C\}\), where \(\lambda_i\) is one bit. This linear map is injective: a nonzero codeword has at least \(s\) support positions, while \(t\) has fewer than \(s\) zero blocks. For each nonzero \(\lambda\), \(t+(\lambda_i t_i)_i\) is zero at all support positions of \(\lambda\) (also if the block was already zero), giving at least \(s\) zeros.
- If \(t\in S\), freeze any \(s\) zero block coordinates, and take any binary \(d\)-dimensional subspace in the other \(D(L-s)\) coordinates. This is available provided \(d\le D(L-s)\); its shifts leave those \(s\) frozen blocks zero.

For every t, partition rows into cosets of \(H_t\). In a coset match row \(a\) to column \(a+t\), and apply §1. Distinct coset members yield distinct rows and columns. Every one of the \(N_0^2\) dense output pairs occurs **exactly once**, because it fixes t and then fixes its coset. A crossing in this matching has difference \(t+\delta\) for nonzero \(\delta\in H_t\), in S by construction. Thus the bank size is at most \(N_0|S|w^2\): for each difference in S choose an arbitrary row (exactly one column follows), and choose two lanes. The total is
\[
   R \le N_0^2\left[1+\frac{w-1}{2^{d/2}}+w^2\frac{|S|}{N_0}\right].
\]
The lower bound \(N^2\) over a field is output flattening: each output has a nonzero diagonal-lane monomial absent from any other output. The signed circuit itself works in every associative unital ring with no requirement of a scalar field.

## 3. Uniform parameters, arbitrary outer side, explicit construction

Choose \(D=6\), \(s=\lceil L/6\rceil\), and \(d\) even with \(d=\gamma L-O(1)\), where \(12\alpha<\gamma<1-H_2(1/6)\) is fixed. The deterministic greedy linear-code construction works: extend a current code by a vector outside the union of balls of radius \(s-1\) around all its points; the extended coset avoids small weights, preserving distance. At each step the forbidden count is \(2^{d_{\rm current}}\sum_{j<s}\binom L j<2^L\) for sufficiently large L, by the usual binary entropy bound and strict choice of \(\gamma\). One may exhaustively try all binary vectors (polynomial in \(N_0\) since \(L=(\log_2N_0)/6\)). The freeze condition \(d\le6(L-s)\) holds. The bank size bound is elementary: for each choice of s zero blocks a fraction \(2^{-6s}\) of labels is possible, so
\[
 \frac{|S|}{N_0}\le \binom Ls\,2^{-6s}
  \le 2^{-\,[1-H_2(1/6)]L+O(1)} ,
\]
where the ceiling causes only an \(O(1)\) exponent error (entropy smooth near \(1/6\)). For a grid side \(N_0\), this proves excess fraction \(O(N_0^{-\theta})\) for every \(w\le N_0^\beta\) and fixed \(\alpha<\beta<\gamma/12\), e.g. \(\theta=\min(\gamma/12-\beta,\ [1-H_2(1/6)]/6-2\beta)>0\). In particular all \(w\) are eventually \(\le m+1\).

For general N choose fixed \(\alpha/\beta<\kappa<1\) and the largest grid side \(N_0=2^{6L}\le N^\kappa\); then \(N^\kappa/64 <N_0\le N^\kappa\). A requested \(w\le N^\alpha\) is at most \(N_0^\beta\) for all sufficiently large N. Partition rows and columns into \(N_0\)-size blocks and pad the last block on each side by zero. The inner width is not padded or split. The resulting product count is at most
\[
    (N+N_0)^2(1+O(N_0^{-\theta}))
      =N^2+O_\alpha(N^{2-\eta})
\]
with \(\eta=\min(1-\kappa,\kappa\theta)>0\) (other choices fixed from \(\alpha\)). A finite number of small sizes can use the ordinary algorithm by enlarging the implicit constant. Width 1 is exact outer product, already \(N^2\) terms. The construction can be enumerated deterministically: finite binary greedy code, explicit cosets, affine labels, and literal bank list. All auxiliary field operations select labels, and none touch the ring data.

## 4. Separate consequences and comparison

- **Subexponential correction for fixed width:** take the full code \(C=\mathbb F_2^L\) with minimum weight 1 and even L, \(D=\Theta(L)\), using the same two branches for t. For fixed width, RS tape gives excess \(2^{-\Omega(\sqrt{\log N})}\) after block tiling, and at width 2 the specialized \(k+1\)-gate B tape improves the constant in its exponent. This is a separate explicit sparse-overhead regime, not the proof for polynomial width.
- **Affine masked transfer:** under B's norm-one physical matching partition, take k to be a square power of 3; code labels m=\(\sqrt k\) in §1. The bank is at most \(w^2 q^2 |S||D|\), where the S,D here are B's quotient and offset pools. With B's \(k\asymp\log q/\log\log q\) and \(|S|/q=O((\log q)^{-4})\), the relative overhang is \(O(w/\sqrt k+w^2 k(\log q)^{-4})=o(1)\) whenever \(w=o(\sqrt k)\). The **new dense constant-distance groups** are not claimed to preserve the norm-one offset restriction, so the polynomial-width theorem is dense only.
- **Matched literature dimensions:** by cyclic permutation of the matrix-multiplication tensor over a field, \(\langle N,w,N\rangle\) and \(\langle N,N,w\rangle\) are the same rank measure. [Brockett–Dobkin 1976](https://doi.org/10.1137/0205041) uses multiplication and division by two in its construction; [Keewoo Lee v2](https://arxiv.org/html/2612.07975v2), lines around Theorem 1.1, reports their \(N^2+o(N^2)\) for subpolynomial widths over characteristic ≠2 and proves \(N^2\le R\le C_\alpha N^2\) over all fields for every fixed \(\alpha<0.172\ldots\). Here the range is narrower than Lee's, but the leading 1 is explicit and the circuit is signed ternary and works over the noncommutative ring data in the stated input orientation. No priority claim before broader comparison and independent proof audit. No square-matrix conclusion.

## Exact QA

fmm_C892_code_thin_exact.py uses no B helpers. Exhausts all ordered coefficients in six local tapes, up through w=9 and k=64, checks every coefficient of a full 64×3 by 3×64 circuit (a dense 4096-output fixture, not a rank record), and recovers the small bridge count 45,461,504 products for a 4096×3 by 3×4096 block using a rank-two binary code of distance two. The latter is a priced exact geometry, under the naive baseline 50,331,648, not a claimed improvement over the best width-three bound. The uniform polynomial-width theorem is analytic rather than inferred from these scouts.
