# F405 — A single all-characteristic hard instance and programmable prime-selective border rank

This is a sparse multiway CW result, not a dense-array, trilinear, exact/asymptotic, or matrix multiplication rank result. Using F399/F402 as two sources inside one literal compiler gives one deterministic reduction from GAP E3SAT-5, with **the same literal binary tensor output in every characteristic** and a known threshold that depends only on whether the characteristic is 2. A constant-factor numerical gap holds for geometric and fixed-base split border rank in every field and the Euclidean real version, with one constant. The same mechanism lets a single tensor solve different independent Boolean minrank problems at any prescribed finite list of primes, with a default branch elsewhere.

## 1. Integer affine Boolean minrank as a literal weighted-port compression

Take any integer symmetric residual \(P(x)=C+\sum_{j=1}^b x_j v_jv_j^\top\), with independent binary controls. Make formal seed rows \(e_i\) and new rows whose values are obtained as minus a sum of distinct earlier rows; add a fresh binary constraint column for each new row, with the fresh pivot coefficient 1. Using copied slots (two negations), addition and negation can synthesize arbitrary integer vectors in size polynomial in the listed support bit length. Let W be the row inventory and U the matrix of constraint columns; the identity on the seed rows and the unit pivots imply \(\ker U^\top=\operatorname{im}W\), \(\operatorname{rank} U=q\) for the q added rows, over every field.

For each v_j add its own slot and assign that diagonal the Boolean value x_j. For a constant offdiagonal \(C_{ij}\), i<j, put one L-edge from seed i to a private \(C_{ij}e_j\) slot, producing \(C_{ij}(e_i e_j^\top+e_j e_i^\top)\). For a diagonal \(C_{ii}\) set seed i to fixed \(\eta_i\in\{0,1\}\) having its parity, then use an L-edge to a private \(\frac{C_{ii}-\eta_i}{2}e_i\) slot if needed. These are integer computations before reducing to the data field, not divisions in characteristic two. Other diagonals, including all constraint slots, are fixed zero. If any seed would otherwise be isolated, add an unused fresh −e_i slot with no L-edge, to supply external binary constraint incidence. Thus the literal offdiagonal entries of \(\mathcal M=\begin{psmallmatrix}L+\operatorname{diag}(b)&U\\U^\top&0\end{psmallmatrix}\) are 0/1, and its exactly compressed residual is \(P(x)\).

The invertible \(2q\)-square pivot \(\begin{psmallmatrix}D&I\\I&0\end{psmallmatrix}\) has inverse upper-left block zero. The remaining Schur complement is precisely \(P(x)\), so the rank is \(2q+\operatorname{rank}P(x)\). Convert each matrix slot to the F398/F399 all-field seven-site Boolean or corresponding two-site fixed diagonal gate. Replace binary edges by the external complete port masks, never by weighted coefficients. All physical modes are concise of dimension 3; the final rank is exactly
\[
                        2+3b+2q+\min_x\operatorname{rank}_K P(x).
\]
Here and below split, geometric, and real versions coincide with that specified formula by the all-field gate lower and the corresponding binary choices of x. The bit bound and construction are not intended to bound the number of literal graph edges linearly in a dense residual description.

## 2. Prime switching with a known baseline

Given any such \(P_0,P_1,\ldots,P_s\) (disjoint Boolean variables, dimensions \(d_j\)) and distinct primes \(p_1,\ldots,p_s\), set \(D=\prod_{j=1}^s p_j\). Compile the block direct sum of \(D^2P_0\) with the s guarded branches
\[
       B_j(x_j)=\begin{pmatrix}P_j(x_j)&p_j I_{d_j}\\
                               p_j I_{d_j}&0\end{pmatrix}.
\]
Each guarded matrix is an allowed constant-plus-rank-one affine residual (append zeros to v_j on its right block). Outside characteristic p_j the guard is invertible regardless of its input, of rank \(2d_j\). In characteristic p_j the two guard blocks vanish and the rank is exactly that of \(P_j\). In characteristic among the selected primes the default block vanishes; otherwise its rank is that of \(P_0\) by nonzero scalar multiplication. Direct sum and independent controls separate minima exactly. Thus subtracting the computable common offset \(2+3b+2q\) and the ranks of the inactive branches gives **exactly one independently chosen Boolean minrank problem** in each specified characteristic and the default elsewhere. All gates and target coefficients are literal, and bit complexity is polynomial in the prime logarithms and the written sparse residuals. The optimization in each branch uses field-independent Boolean choices.

## 3. Uniform factor gap on literally identical outputs

From one Feige instance with M source clauses, build both F399 and F402 over the same source. Keep notation m for F399's cubic E1 clause count, and n,k,f=kn,B,c,\ell as in F402 for its Eulerization and loop-counts, so \(m=66(32M/5)\), \(n\le35644M\). Let \(P_1\) be the F399 m-square residual, and \(P_2(x)=A_H+\operatorname{diag}(x)\) for H the pendant augmentation of the F402 interlacement graph J on f vertices, **before** its seven-site compiler. It has dimension \(N=2f\), and (F394,F397) its binary rank minimum is
\[
               2f+c-\ell-\kappa(\Gamma).
\]

Take the residual equal to the direct sum of k copies of \(4P_1\) and the guard \(\begin{psmallmatrix}P_2&-2I_N\\-2I_N&0\end{psmallmatrix}\). The following count avoids paying extra vertices per interlacement edge. For each odd branch start with m true seeds and give each its own four-slot program \(-e_i,e_i,-2e_i,2e_i\) (third slot is the negative sum of the two distinct copies of e_i). Use the \(2e_i\) as the working seeds in the 10m-row F399 program, so each copy costs 14m constraint columns, 15m left slots, and 4m Boolean diagonals. The middle matrix H already has binary edges: put them directly on the N left seeds of the guard, leave the N right seeds fixed zero, and add two distinct slots \(-e_{\rm right}\) per matched pair, each joined to its left seed. This yields exactly \(-2I_N\) and uses 2N new constraints, 4N left slots, and N Boolean diagonals. There are no isolated seeds or columns, even if J contained isolates. The literal final graph has \(78km+17N\) vertices. Its 0/1 coefficients and topology are independent of the field. Its common offset is
\[
                                L_0=2+40km+7N.
\]

* **Odd characteristic or zero**: the guard gives rank 2N. YES is \(r=L_0+2N\); NO has \(r\ge L_0+2N+k\epsilon m/88704\) by the k odd branches, unchanged by the invertible factor 4.
* **Characteristic two**: all odd residuals vanish; the guarded part computes the expected minrank exactly. YES has \(r\le L_0+2f+c-\ell-kB\); NO has \(r\ge L_0+2f+c-\ell-kB+3\epsilon kM/4\).

Both positive thresholds lie in \([1,C_* kM]\) for an absolute constant \(C_*\), by the stated linear size bounds, and each gap is at least a fixed positive multiple of kM. Therefore there exists one numerical approximation factor \(1+\eta>1\) separating YES and NO over every characteristic, whether estimates are one-sided or two-sided. The k copies are essential for this proof: one odd branch would in general give a vanishing relative gap after the characteristic-two graph blowup. Field-specific thresholds are explicit integers; no same-threshold claim.

Matched prior and trace of sources: F399/F402 compare with Ganz's current trilinear exact results (2612.02001, 2612.04058) and multiplicative complex/real results (2612.02657, 2612.05202 Thm. 10.1/Prop. 10.5). The latter already treats a characteristic-zero gap in the completion-with-deletions objective. The distinct result here is the prime-selective uniform compiler and the same literal all-characteristic gap. F390's fixed ordinary matrix-rank switch can select field drops, not an arbitrary independent optimizing rank problem; here the normal complement absorbs each inactive optimization exactly. No absolute novelty claim or public dissemination.



Replay: python3 f405-replay/verify_single_input_characteristic_switch.py. PASS: 4,320 residual-rank checks on the independent default and primes 2/3/7, 180 full hyperbolic computations, 450 explicit unified-guard rank checks on Q/F2/F3/F5/F7/F11, and three exact physical mode-count fixtures. The finite profiles verify characteristic switches and no field-dependent graph construction; the proofs give the general case.
