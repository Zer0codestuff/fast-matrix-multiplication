# C977 — semisimple relative-label shadow obstruction, and a matching width-three exponent

Local, architecture-only. Let \(G\) be a finite abelian label group of size \(q\), and \(F\) a coefficient field of characteristic not dividing \(q\). Let \(M(u)\) be a fixed \(w\times w\) rank-at-most-one matrix function of the relative evaluation point \(u=t-i\). Suppose the off-target error coefficients of \(M(t-i)-\mathbf1_{t=i}I_w\) lie, coordinatewise, in one scalar helper subspace \(V\subset F^G\) of dimension \(D\), for each target label \(i\) in all of \(G\) (or a sufficiently dense subset). Then for \(w\ge3\) the helper space necessarily has square-root order:
\[
      q\le\binom{D+1}{2},\qquad
      q\le1+\binom{D}{2}\quad\text{if }G\text{ has exponent }2.
\]
For \(T\subset G\) instead of all labels, replace \(D\) in the two inequalities by \(D+q-|T|\). This distinguishes the sub-square-root private tapes C975/C976 from a naive semisimple full relative-label architecture with one small common shadow. It is not a lower bound for all tapes, uneven/small target subsets, or a full masked multiplication formula. In particular no obstruction to the nonsemisimple finite characteristic trace construction C903 follows.

## 1. Determinant spike forces a full Fourier sumset

Extend scalars algebraically. Write \(L=M-\mathbf1_{u=0}I_w\), and let \(S\) be the union of Fourier supports of its coordinate functions, in the dual group of \(G\). If all translates lie in \(V\), their span is translation invariant and includes every character from this union, by semisimplicity; hence \(|S|\le D\). More generally choose a generic linear combination of the L coordinates whose Fourier support is exactly \(S\). Its full translates span \(|S|\) dimensions; retaining only translates in \(T\) can remove at most \(q-|T|\) columns from this spanning family, giving \(|S|\le D+q-|T|\) even without translation invariance of \(V\). In particular \(|T|\ge q-D\) still forces \(D=\Omega(\sqrt q)\).

When \(u\ne0\), \(L(u)=M(u)\) is rank at most one. At zero its rank is at least \(w-1\), since the lost \(I_w\) has full rank and \(M(0)\) rank at most one. A \(2\times2\) minor nonzero at zero is therefore a nonzero multiple of the delta function. Its Fourier support is the entire dual group, since \(\operatorname{char}F\nmid q\), while forming the minor involves products of coordinate functions and forces its support into \(S+S\). Thus every dual character must be a sum of two elements of \(S\). Counting unordered pairs with repetition gives the inequalities; in exponent two all repeated pairs give only the identity character. The proof does not assume PSD, diagonality, formulas for Fourier coefficients, or numeric interpolation.

## 2. Width three shows that the exponent is attainable

On \(G=H\times K\) with both sizes at least 4, write \(u=(x,y)\), and set
\[
 M(u)=\mathbf1_{u=0}I_3-\mathbf1_{x=0}E_{11}-\mathbf1_{y=0}E_{22}.
\]
It is \(E_{33}\) at zero, \(-E_{11}\) on \(x=0,y\ne0\), \(-E_{22}\) on \(y=0,x\ne0\), and zero otherwise. Each gate is a single signed ordered lane pair or absent. The error under any translation lies in the sum of functions of x and functions of y, a space of dimension \(d=|H|+|K|-1\). No spectral argument or coefficient-field assumption is needed for this upper.

Evaluation on the edges of a spanning tree of the complete \(H\)-by-\(K\) grid is an information set for additive functions \(F(x)+G(y)\): fix one gauge, then edge data solve the vertex values by a recursion along the tree, with no division. There are two edge-disjoint such information sets: choose two edge-disjoint Hamiltonian cycles in a \(4\)-by-\(4\) core (offset matchings \(\{0,1\}\) and \(\{2,3\}\) modulo 4), drop an edge from each, and attach remaining vertices as leaves to distinct core vertices in the respective trees. Take the first-stage target set outside the first tree, with that tree as helpers; take the remaining targets with the second tree as helpers. Within a stage, after removing physically crossed terms, its gate values give \(d_{\rm wanted}(t)+F(x)+G(y)\), with \(d_{\rm wanted}=0\) on helper labels by choice of target subset and with F/G determined only by the retained pairs of that stage. Thus \(q+2d\) private gates suffice over any associative unital ring, all A factors before B. When \(H,K\) comparable in size, overhead is \(O(\sqrt q)\). A literal crossed pair's two lane factors are determined by its two relative labels, independently of helper choice. The correction bank still has to be paid.

Analogously for any fixed \(w\ge3\), split \(G\) into \(w-1\) direct-product axes and subtract the diagonal coordinate \(\ell\) on the subgroup where only axis \(\ell\) may be nonzero. At most one such term fires at nonzero \(u\); all fire at zero leaving the last lane. This gives invariant error support size \(O_w(q^{1-1/(w-1)})\) when axes are balanced. No two disjoint helper proof or optimized gate claim is attached to this last generalization.

## 3. Prior context and targets

Fourier uncertainty is classical; the conclusion here is the delta-minor reduction for the specific rank-one relative-label model. Existing exact private tapes with smaller overhead use nontranslation-invariant feature charts or different label maps. Characteristic equal to the label prime is not semisimple and is intentionally excluded from the obstruction. The gap between the \(\sqrt2\) Fourier sumset constant and the balanced-product helper count is not settled by this argument. No user-facing or publication claim.

## 4. Fewer helper gates, and all widths using affine directions

For the width-three grid, after correction the \(q\) literal evaluation gates on all target points are
\[
             Y_{xy}=D_{xy}-F_x-G_y
\]
where \(F_x\) is the sum of lane-1 diagonal products over its row and \(G_y\) the lane-2 sum in its column. Pay one ordered helper per row and per column, with equal-position block the corresponding single lane in all its positions, to get these sums after crossing correction. Thus \(q+|H|+|K|\) private products suffice. All the helpers' own raw crossed pairs were already present in the main tape bank: for same-row distinct points choose a third position in that row as the main evaluation, and likewise for columns. For a partially padded grid with some targets absent, an unrepresented helper crossing occurs only in a row or column with exactly two target positions; these can be paid separately (at most one unordered lane pair per such line).

If 2 is invertible, save one more gate when extra bank keys are allowed. Use \(|H|-1\) row differences and \(|K|-1\) column differences (each one projected rank-one helper), and choose two rows \(I\) and two columns \(J\). One helper has the literal rank-one block \(-E_{33}\) in the rectangle, \(E_{11}\) on its row arms, \(E_{22}\) on its column arms, and zero elsewhere. After crossing correction it is \(H'=F_I+G_J-\sum_{I\times J}D_{xy}\), where the sums over \(F,G\) are over the selected rows/columns. Hence \(H'+\sum_{I\times J}Y_{xy}=-(F_I+G_J)\). Divide by 2 after subtracting known row/column differences to recover one reference \(F_x+G_y\), then recover all D values. For this fixed set of main evaluation outputs the additional \(d=|H|+|K|-1\) gates are minimal in odd characteristic: the quotient by the main output span contains a \(d\)-dimensional required nuisance.

In characteristic 2 at least \(d+1\) helpers are needed **with these fixed main evaluations**, not as a general translation-equivariant lower. If exactly \(d\) helped, all projected helpers would lie in the span of main outputs and targets, where the general coefficient has local diagonal \((c_{xy}+a_x,c_{xy}+b_y,c_{xy})\) and \(\sum a_x=\sum b_y\). Rank≤1 forces \(c_{xy}=0\) if any of \(a_x,b_y\) is zero, and otherwise \(a_x=b_y=-c_{xy}\). If one class is identically zero the nuisance image has zero global total. Otherwise the nonzero a's and b's have common value \(\lambda\), supports \(I,J\) with \(|I|\equiv|J|\bmod2\), and \(c=-\lambda\) on their rectangle. Modulo the main outputs (replace \(D_{xy}\) by \(F_x+G_y\)), the global nuisance total becomes \(\lambda |I|(1-|J|)=0\) in characteristic 2. Thus no rank-one helper in the allowed span reaches a nuisance of nonzero global total. This formalizes the extra one in the row-and-column helper count for this main tape only.

The relative-label construction works at **any width with square-label plane** using distinct one-dimensional subgroups instead of coordinate axes. Take \(G=\mathbf F_s^2\) and \(w-1\le s+1\) different lines \(L_a\) through zero. Set
\[
 M(u)=\mathbf1_{u=0}I_w-\sum_{a=1}^{w-1}\mathbf1_{u\in L_a}E_{aa}.
\]
Different lines meet only at zero, so this is rank-at-most-one everywhere, with last lane at zero. Pay one helper per affine coset per chosen direction, summing its desired lane; the gate count is \(k+(w-1)s\) for any target subset of size \(k\) in the plane, using only main gates at target labels. For a complete plane \(k=s^2\) every helper crossing reuses a main crossing by the third-label argument. This is like the known square-root matched private trade numerically, but uses functions depending only on relative label and with a literal coset-bank mechanism. Higher-dimensional partial spreads give other bank/filter tradeoffs without an automatic improvement of the previous optimized global affine width exponents.

## 5. Exact invariant helper dimension 6 on sixteen binary labels

On \(G=\mathbf F_2^2\times\mathbf F_2^2\), choose the six Fourier indices \(S=\{(a,b):a\cdot b=1\}\) and \(s_0\in S\). Their sum \(K(u)=\sum_{s\in S}\chi_s(u)\) is 6 at zero and \(\pm2\) elsewhere by summing the elementary bilinear form over a,b (or because every nonzero dual difference has exactly one unordered representation). Put \(f=(K+2\chi_{s_0})/8,\ g=(K-2\chi_{s_0})/4\). Then \(f(0)=g(0)=1\) and \(fg=0\) away from zero. Thus \(M=\delta_0 I_3-fE_{11}-gE_{22}\) is rank-at-most-one pointwise and has error Fourier support exactly S. This attains the architectural dimension lower \(D\ge6\) for q=16, all 2-invertible coefficient rings for the upper. It is not a D=6 existence claim for arbitrary q or an asymptotic improvement.

Represent group labels as four bits with low two bits for a and high two for b. Then \(S=(5,7,10,11,13,14)\). The two disjoint helper sets \((1,2,3,4,5,8)\) and \((0,6,7,9,10,11)\) have character evaluation determinants 64 in this order; hence the two-stage recovery works modulo any odd prime power and over arbitrary 2-invertible rings. See the exact replay of all shifts and helper evaluations.
