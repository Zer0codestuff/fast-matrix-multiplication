# F412 — A literal five-way CW family with simultaneous binary, geometric, and real border-rank separation

Let k be any positive even integer. There is one explicit 0/1 five-way weight-two CW tensor with all mode dimensions \(6k+2\), concise over the fields below, with the following simultaneous ranks:
\[
\begin{array}{c|c}
\text{rank notion and field}&\text{value or bound}\\
\hline
\text{geometric and base split, characteristic two}&6k+2\\
\text{complex geometric}&15k+2\\
\text{real Euclidean}&\ge 15k+2+\lceil 15k/241\rceil .
\end{array}
\]
The real lower also holds for fixed-base split over any formally real field. The geometric middle equality holds over every odd characteristic outside a finite exception set, including 101, and over the prime field F101 itself the split equality holds. The binary-to-complex ratio tends to 5/2, beyond the value 2 from the five-mode case of F392; real/complex separation is linear in generator width on a literal binary family of only five modes (F385 used six and weighted targets). No assertion about exact ordinary or asymptotic rank: in particular the real lower is not inferred to tensorize. This is an auxiliary CW family, not a dense MM result.

## 1. One fixed certified generator

Use the five blocks \(U_i\) of width six specified in f412-replay/binary_distinct_profile_candidate.json: all \(U_i\) are binary and invertible over F2. For i≠j let the 0/1 integer block \(A_{ij}\) be the canonical lift of \(U_i U_j^\top \bmod2\). Put \(A_{ii}=0\) and define \(\Omega_i=A\pi_i-\pi_i A\) as in F411 on the 30 generator directions. Set \(J=\sum_{i=0}^4 i\,\Omega_i\). Over F101 the 30-square J is invertible, and the five operators \(T_i=J^{-1}\Omega_i\) generate the entire \(M_{30}(\mathbb F_{101})\): the certificate contains 900 independent words, supplied by their parent word and generator (with the empty initial word). This is an exact modular witness, not a numerical irreducibility test or a calculation solely over R. Since J and the forms start integral, clearing denominators of those same finitely many words proves that J is invertible and the word span full over Q, hence over C and R, and also modulo all but finitely many odd primes. Concision of every generator leg there follows because a generator in the kernel of all adjacent blocks would lie in ker J; in characteristic two each cross block is invertible.

The actual output at width \(6k\) replaces each A block by \(A_{ij}\otimes I_k\). This is still entirely 0/1, with the five native CW corners and the specified two-site blocks. A diagonal completion and all \(\Omega_i\) therefore live on \(V_0\otimes K^k\), \(V_0=K^{30}\), whose dimension is \(30k\). By F411 border is \(30k+2\) minus the maximum common isotropic dimension for these forms.

## 2. Binary and split-complex exact values

In characteristic two with uninflated n=30, the full Gram matrix of the stacked \(30\times6\) matrix U has the correct offdiagonal blocks by design, allowing its diagonal blocks \(U_iU_i^\top\) in the completion. Its rank is six: each U_i invertible assures U injective, and U transpose surjective. Inflating by \(I_k\) gives rank \(6k\). The single-mode concise flattening gives the matching lower \(6k+2\). These witnesses are binary, and no coefficient extension is needed.

In characteristic zero the alternating \(J\otimes I_k\) is nondegenerate, hence a common isotropic space has dimension at most \(15k\). Over \(\mathbb C\), or any applicable split field with \(-1\) square, take a dot-product-isotropic half-space \(W\subset K^k\); the span of \(e_{2j-1}+\sqrt{-1}\,e_{2j}\) for \(1\le j\le k/2\) suffices. Then \(V_0\otimes W\) is common isotropic for all \(\Omega_i\otimes I_k\), attaining \(15k\). All odd algebraically closed characteristics satisfying the invertibility certificate have the same construction. In F101, take \(\sqrt{-1}=10\). The best physical balanced-as-possible vertex cut has at most \(12k+2\) dimensions on its short generator side; here the 15k+2 lower really uses the nondegenerate combination of common isotropic forms, not one physical cut.

## 3. Quantitative antidefect under positive multiplicity dot product

Work over a formally real K of characteristic zero (in particular R). Let L be any common isotropic plane of dimension \(d=15k-\delta\) for the inflated forms. Under \(J\otimes I_k\), \(\dim(L^\perp/L)=2\delta\). Every \(T_i\otimes I_k\) is selfadjoint for that alternating form, and sends L into \(L^\perp\). There are only **three** necessary generators beyond the identity: \(\sum T_i=0,\ \sum i T_i=I\) yield \(T_4=I+3T_0+2T_1+T_2\) and \(T_3=-I-4T_0-3T_1-2T_2\).

Let \(L_j\) be the subspace of \(x\in L\) for which all words of length at most j in those three generators send x into L, with \(L_0=L\). On \(L_{j-1}\), each word W of length j lands in \(L^\perp\): its length j−1 suffix lands in L and its leftmost generator carries that into \(L^\perp\). Requiring W to land in L loses at most \(2\delta\) dimensions on \(L_{j-1}\). Thus
\[
           \dim L_4\ge d-2\delta(3+9+27+81)=d-240\delta .
\]

Every modular-certified basis word has length at most eight, so in characteristic zero the words of length at most eight already span the full \(M_{30}(K)\); replacing \(T_3,T_4\) by their affine expressions does not increase word length. For \(x\in L_4\), split any length≤8 word as \(W_1W_2\) with both lengths≤4. Selfadjointness of the generators makes \(W_1^\dagger\) its reversed word, and
\[
            \langle x,(W_1W_2)x\rangle_{J\otimes I}
            =\langle W_1^\dagger x,W_2x\rangle_{J\otimes I}=0
\]
since both vectors are in L. Inserting the linear combination for \(J^{-1}\in M_{30}(K)\) therefore gives \(\sum x_i^2=0\) on the real coordinates. Formal reality forces x=0, so \(d\le240\delta\) and \(15k\le241\delta\). This bounded word-length lower, not simply exclusion of exact invariant Lagrangians, creates an unbounded additive separation.

Even without a word-length certificate, the module closure method gives a weaker explicit bound: choose one complement \(L^\perp=L+E\) of dimension \(2\delta\). The algebra closure \(\mathcal A L\) for \(\mathcal A=M_{30}(K)\) acting on the first factor lies in \(L+\mathcal A E\), whose dimension is at most \(d+1800\delta\). Matrix units imply \(\mathcal A L=V_0\otimes U'\) for some multiplicity subspace \(U'\), and its alternating form is nondegenerate since the dot product on \(U'\) is positive definite in the above algebraic sense. Hence \(2d\le d+1800\delta\), recovering the independent \(\delta\ge15k/1801\) sanity bound.

The core projective/completion model is F383/F411; F392 is the relevant literal graph-CW predecessor, not a competing dense matrix multiplication result. The algebra span, rank certificate and explicit shape are supplied locally. No upload or publication.

Independent replay: python3 f412-replay/verify_five_way_characteristic_and_real_separation.py. PASS: rank 6 of all five binary factors and all ten cross blocks, J determinant 49 mod101, rank 900 with word-array determinant 40 mod101 using independent reverse-column elimination, word length at most eight, best physical base cut 14, and fifteen inflated isotropic restriction checks at k=2,4,8. The nondegenerate pencil and word strength lift from this checked modular witness to characteristic zero. The real estimate remains analytic, not fitted to small widths.
