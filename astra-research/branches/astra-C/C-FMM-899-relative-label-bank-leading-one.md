# C899 · Relative-label product bank: leading one up to (1/2) log₂(4/3)

**Candidate theorem with proof, pending independent audit.** For every fixed \(0<\alpha<\frac12\log_2(4/3)=0.20751875\ldots\), uniformly for \(1\le w\le N^\alpha\), ordinary dense \((N\times w)(w\times N)\) has exact bilinear rank at most \(N^2+O_\alpha(N^{2-\eta})\), some \(\eta>0\), over the algebraic closure of F2 and fields containing the requisite finite binary subfield per instance. The ordered formula works also in an associative algebra with a central copy of that requisite field. Output flattening gives \(N^2\) over fields. **Not a signed-ternary/all-rings theorem and not claimed over fixed F2.** C893 remains stronger on coefficient/ring scope. This uses C898's private tape with two disjoint helper bases and replaces the \(w^2\) bank per crossing pair by at most \(q\) ordinary products per physical pair plus *relative codeword*, not per matching. No full square claim or priority before literature audit.

## 1. Two disjoint helper bases of the same evaluation code

Use C898's monomial shadow lemma for \(q=2^\ell\) and \(w\le q^\beta\) with any fixed \(\beta<1\). Lane exponents \(a_p=p(2^a-1)\) are fixed within Fq, and all translates of nonzero difference exponent monomials, and the constant, lie in a space \(V\) of dimension \(D=O_\beta(q^{1-\delta})\) for some \(\delta>0\). Its evaluation matroid on Fq has rank D. It is invariant and transitive under additive translation: for any monomial with exponent in the downset, its translate is a linear combination of the same downset by the same binary identity. Translating back shows this is an automorphism, so translates of an evaluation basis have uniform point incidence. For every subset \(A\subseteq\mathbb F_q\), averaging the size of its intersection with a translated basis yields
\[
           r_V(A)\ge D\,|A|/q.
\]
By the [Edmonds matroid partition/union theorem](https://doi.org/10.6028/jres.069b.004), the maximum size of a union of two independent subsets is \(\min_A(q-|A|+2r_V(A))\). Since \(2D\le q\) for large q, this is at least \(2D\): indeed \(q-|A|+2D|A|/q\ge2D\). It is also at most \(2D\), so there exist two disjoint bases \(S_0,S_1\) of size D. They can be found with the usual deterministic matroid-partition algorithm and field rank oracle. Equivalently the dual has rank \(r_*(A)=|A|+r_V(F_q\setminus A)-D\ge(1-D/q)|A|\ge |A|/2\), so the elementary matroid partition criterion partitions it into two independent sets; extend these to dual bases and take complements. **One does not assume the complement of an arbitrary chosen helper basis is spanning.**

With target positions labeled by **all** Fq, run the C898 diagonal construction twice:
1. Over target \(F_q\setminus S_0\), use all q evaluation gates and interpolate helper \(S_0\).
2. Over target \(S_0\), use only evaluation gates \(S_0\cup S_1\) (2D) and interpolate helper \(S_1\).

The second tape needs no smaller field or re-labeling. The C898 proof only requires that for its gate-point set the matched target i itself is included and is disjoint from helpers; the exact equations do not require that the gate-point set equal all Fq. Both tapes use the **same lane exponents** and literal factors at \(t_{\rm eval}\):
\[
 A_{i}(t_{\rm eval})=\sum_{p=0}^{w-1}(t_{\rm eval}-i)^{a_p} A_{i,p},
 \qquad
 B_{i}(t_{\rm eval})=\sum_{p=0}^{w-1}(t_{\rm eval}-i)^{-a_p} B_{i,p},
\]
with each factor at its pole (including lane zero) interpreted as zero. Each gate multiplies the sum over its own targets in A by the sum over its targets in B; each output uses its appropriate helper-interpolation routing. Matched terms are exact; all errors are on crossings. All q targets are covered at private cost \(q+2D=q+O_\beta(q^{1-\delta})\). The error terms of the two tapes are not identified by their output weights, only by their input factors as below.

## 2. Additive labels make cross gates match literally across different target differences

Use C893's binary linear code \(C\le\mathbb F_2^L\), dimension \(\ell\), grid side \(N_0=2^L\), \(q=2^\ell\), and fixed additive linear isomorphism \(\iota:C\to(\mathbb F_q,+)\). Let
\[
 S=\{v:\exists 0\ne c\in C,\ \operatorname{supp}c\subseteq Z(v)\},
 \quad \Psi(C)=\sum_{c\ne0}2^{-\mathrm{wt}(c)}.
\]
Then \(|S|/N_0\le \Psi(C)\). For desired difference \(t\notin S\), the subgroup \(H_t=t\cdot C\) of coordinatewise binary products is injective on C. For each of its cosets choose an arbitrary reference row \(a_0\), match row \(a_0+t\cdot c\) to column \(a_0+t\cdot c+t\), and label this matched position \(i=\iota(c)\). Thus every good-difference coset has all q labels exactly once, and every good output is unique. For \(t\in S\) skip matchings and compute the desired pair's dot product classically (cost w products per pair). No freeze subspace or high-weight bound is needed for bad t, though the C893 code already provides one.

Consider a crossing at physical row \(x\) of label \(i=\iota(c_i)\) and physical column \(y\) of label \(j=\iota(c_j)\) in one good-difference group. Put \(c=c_i+c_j\ne0\) and physical difference \(v=x+y\). Then
\[
                  v=t+t\cdot c,\qquad
                  \operatorname{supp}c\subseteq Z(v),\qquad i-j=\iota(c).
\]
For its term at any evaluation point \(t_{\rm eval}\) of either tape, put \(u=t_{\rm eval}-i\). This product of actual data forms is exactly
\[
 \left(\sum_p u^{a_p}A_{x,p}\right)
 \left(\sum_r (u+\iota(c))^{-a_r}B_{y,r}\right),
\]
with the same zero-pole conventions. It depends only on the tuple \((x,y,c,u)\), **not** on the choice of t, the coset reference, either target interpolation subset, or output decoding weight. This is the reason to use the second helper set in the *same* field without any local relabeling. A globally reused gate may be added with different field coefficients to different outputs; costs are products only. Bank entries never use another output as a multiplicative operand.

For each nonzero \(c\), there are \(N_0\cdot2^{L-\mathrm{wt}(c)}\) physical pairs with \(v\) zero on its support (choose arbitrary row, then v determines column). There are at most q choices of u. Bill the entire bank:
\[
    \#\text{bank}\le q N_0^2\Psi(C).
\]
The cost of directly computing bad-difference outputs is \(w N_0|S|\le q N_0^2\Psi(C)\) as \(w\le q\). All paid goods' private gates cost at most \(N_0^2(1+2D/q)\). Both bounds are upper estimates and permit overcounting keys; there is no need to identify the actual smaller pool. This count **does not sum \(w^2\) lane monomials** or assume a grouped-outcome equality makes arbitrary exact gates interchangeable; it uses matching literal factors.

## 3. Uniform choice of parameters and all sizes

Put \(c_0=\log_2(4/3)\). Fix \(\alpha<\tau<\gamma<c_0/2\), choose \(\beta<1\) with \(\tau<\beta\gamma\), and take code dimension \(\ell=\gamma L-O(1)\). C893's weighted enumerator construction gives \(\Psi(C)\le 2^{1+\ell-c_0 L}\). It may be used verbatim (the maximum-weight penalty is harmless in this rate range \(\gamma<2/9\)), or use conditional expectations on the enumerator alone. Consequently for all \(w\le N_0^\tau\), eventually \(w\le q^\beta\), and
\[
 R\le N_0^2\left[1+O_\alpha\left(N_0^{-\gamma\delta}+N_0^{2\gamma-c_0}\right)\right].
\]
Both powers are negative by strict choices. For arbitrary outer side N, use \(\alpha/\tau<\kappa<1\) and the largest power of two \(N_0\le N^\kappa\); then \(N_0>N^\kappa/2\) and \(w\le N_0^\tau\) eventually. Split only the outer axes into \(N_0\)-size rows and columns, zero-pad their remainder, and apply the same field circuit to each block pair with inner width unchanged. This costs at most \((N+N_0)^2(1+O(N_0^{-\theta}))\), the stated power-saving excess, uniformly in w. Width 1 already costs \(N^2\). The only required subfield is Fq for that grid parameter, not two fields of different degrees. A fixed finite data field cannot be treated by letting q grow; simulation of extension multiplications is not a leading-constant-preserving descent.

## Verification and novelty boundary

fmm_C899_packed_helper_bank_exact.py constructs and verifies disjoint full-rank helper bases on two fixtures, exact routing for both private tapes, every ordered diagonal coefficient on both tapes, and explicit equality of input factor arrays for every repeated physical relative-label tuple. The q64/w3 fixture compares >2 million bank uses; the proof is not inferred from small q. The finite QA uses search for fixture bases while the theorem uses the deterministic matroid theorem.

Compare [Lee v2, Theorem 1.1](https://arxiv.org/html/2612.07975v2): all fields, quadratic-order rank for \(\alpha<0.172\ldots\), with a width-dependent constant \(C_\alpha\); this theorem improves both the extent of the quadratic rank conclusion and its leading constant **in the narrower field family where the recruited subfields exist**, with no fixed-field binary implication. The position relative to every older large-field paper still needs independent literature audit. No task, commit or result has been published.
