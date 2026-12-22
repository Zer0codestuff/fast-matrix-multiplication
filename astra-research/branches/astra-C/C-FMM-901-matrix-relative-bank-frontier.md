# C901 · Matrix-mask generalization of the C899 bank, no improved parameters yet

**Structural reformulation, not a new upper bound.** Replace the diagonal coordinate masks of the binary dense bank by any linear operator family. It gives a precise finite optimization that could increase the .207518… prime-field threshold while retaining the same trace private tape; small scouts show no gain. This does not claim universal optimality of the diagonal family.

Let \(G=\mathbb F_2^L\), \(N_0=2^L\), and \(\mathcal A:C\to\operatorname{End}(G)\) be linear from a binary d-dimensional label space C (no requirement that its matrices commute or that \(\mathcal A\) is injective as a map; to get a useful bank one will want small images below). Put \(q=2^d\), \(B_c=I+\mathcal A(c)\) and
\[
            S=\bigcup_{c\ne0}\operatorname{im}B_c,\qquad
            Z(\mathcal A)=\sum_{c\ne0}2^{-\dim\ker B_c}.
\]
For \(t\notin S\), \(c\mapsto \mathcal A(c)t\) is injective: nonzero kernel c would give \(t=B_c t\in S\). Thus its image is a size-q subgroup \(H_t\). A physical crossing of relative label c in a good matching has difference \(v=t+\mathcal A(c)t=B_ct\). Fix the same additive isomorphism C to Fq as C899. The relative label still determines the difference in the two matching position labels, hence every bank product is identified by the same full \((x,y,c,u)\) key as in C899. There are exactly \(N_0|\operatorname{im}B_c|\) such physical relative pairs for each nonzero c (upper bill); taking all q u choices gives price \(q N_0^2 Z(\mathcal A)\). Bad \(t\in S\) use the ordinary dot product within that same order since \(w\le q\). No other part of the private tape changes. The diagonal case \(B_c=\operatorname{diag}(1+c_i)\) gives \(Z(\mathcal A)=\Psi(C)\).

**A finite block route.** Suppose a fixed local linear family \(A:\mathbb F_{2^b}\to\operatorname{End}(\mathbb F_2^m)\) has
\[
    \chi=\mathbf E_{u\in\mathbb F_{2^b}} 2^{-\dim\ker(I+A(u))}
             < (3/4)^m.
\]
Let a random outer linear code over \(\mathbb F_{2^b}\) of length L and dimension d' act coordinatewise by these local blocks, so total physical side is \(2^{mL}\) and q=\(2^{bd'}\). For each nonzero outer input the symbols are independent uniform, giving \(\mathbf E Z=(q-1)\chi^L\). Conditional expectation gives the same deterministic bound; for each nonzero coefficient vector and partially set outer matrix, each output symbol is either fixed or uniform, independently across columns, so each local factor is exactly accessible. The condition \(Z<1\) excludes a nonzero parameter mapping to zero operator. Thus this would enlarge the leading-one threshold to any \(\alpha<-\log_2\chi/(2m)\). The direct diagonal block realizes equality \(\chi=(3/4)^m\), no gain. This establishes a concrete small-block criterion for wider geometry, not an unconditional improvement.

**Negative scout.** fmm_C901_matrix_relative_bank_scout.cpp exhausts the \((m,b)=(3,3)\) linear matrix families (one lex echelon basis per subspace), finding optimum \(\chi=27/64=(3/4)^3\). Randomized local scans for \(3\le m\le7\), several \(b\) close to m, likewise did not beat the matched diagonal score. These larger scans are not lower bounds. For \(m=3\) the exact loop picks first nonzero x with independent y, then the least z of its coset outside the selected 2-space, using x<y<x+y; each 3-subspace has a unique such sorted coset-basis representation. The logged best matrix families are literal binary matrices. No positive result is inferred from this scout.

**What is not blocked.** If the \(\mathcal A(c)\)'s are all idempotent, linearity forces commuting (expand \((P+Q)^2\) in characteristic two), so they are simultaneously diagonalizable over F2; those do not improve the diagonal geometry by conjugacy. Noncommuting families with low-rank \(I+\mathcal A(c)\), or globally coupled product banks rather than the stated isolated keys, remain candidates. A rank-only triangle lower bound is weak: \(B_c+B_{c'}+B_{c+c'}=I\) for distinct nonzero c,c', so their ranks sum to at least m, but this alone neither shows diagonal optimality nor rules out a gain. No MM or coding-hardness claim is made.

## Proven no-gain criterion: any simultaneously triangularizable local family

If the local operators \(A(c)\) are simultaneously triangularizable (even over an algebraic extension of F2), the average \(\chi\) cannot beat the diagonal rate \((3/4)^m\). Let \(\lambda_j(c)\) be their diagonal entries in this common basis; each is an F2-linear function of c into the extension. For every j choose an F2-linear functional \(\phi_j\) on the finite span of its values and 1, with \(\phi_j(1)=1\). Define the **binary linear** code \(u(c)=(\phi_j(\lambda_j(c)))_j\). The number of diagonal zeros of \(I+A(c)\) is at most \(\mathrm{wt}(u(c))\), since a zero requires \(\lambda_j(c)=1\). Its nullity is at most the number of zero diagonals (retain the triangular principal submatrix on the other positions), so
\[
  2^{-\operatorname{null}(I+A(c))}\ge 2^{-\mathrm{wt}(u(c))}.
\]
Average uniformly over c and expand the exact binary identity \(2^{-u_j}=3/4+(1/4)(-1)^{u_j}\). Every product character of a binary linear code has expectation either 1 (if trivial) or 0, and all expansion coefficients are nonnegative. The empty character contributes \((3/4)^m\), proving the claim. In particular commuting/eigen-flag variants and nilpotent upper-triangular couplings cannot improve the finite-block criterion; an actual gain here demands no shared triangular flag. This is a fixed structural obstruction, not a proof over all noncommuting families.
