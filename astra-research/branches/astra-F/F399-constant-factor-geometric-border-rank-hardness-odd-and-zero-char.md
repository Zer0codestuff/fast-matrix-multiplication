# F399 — Constant-factor hardness of geometric border rank in every non-two characteristic

There is an absolute \(\eta>0\) such that approximating geometric border rank within \(1+\eta\) is NP-hard in **every fixed field of odd or zero characteristic**, and so is approximating Euclidean real border rank. The output is the **same literal 0/1** sparse-listed, scalar-width, variable-arity CW edge tensor regardless of the choice of those fields, all modes fully concise of dimension 3. Base-field split rank has the same gap. The construction has linear size per clause and uses only fixed-size graph gadgets. It sharpens exact hardness F398 (characteristic zero) and is separate from F397 (exact geometric hardness in characteristic two). No constant-factor result in char2, trilinear or dense-array-input hardness, hard asymptotic rank, or dense matrix multiplication claim.

### 1. Gap on a cubic positive exact-one formula, with explicit counts

Use [Feige, Proposition 2.1.2](https://courses.cs.duke.edu/spring07/papers/p634-feige.pdf): for some absolute \(\epsilon>0\), distinguishing satisfiable E3SAT-5 from formulas with every assignment violating \(\epsilon M\) of M clauses is NP-hard. The source has exact three distinct literals per clause and exact five occurrences per variable, hence \(N=3M/5\) variables.

Here and below write E1 for the positive exactly-one-of-three Boolean relation (three distinct variable labels in every clause). For each source variable create \(x^+,x^-\), and a local true vertex T forced by the three clauses E1\((T,a,b)\), E1\((T,b,c)\), E1\((T,a,c)\). If T=0 their equations would force \(a=b=c\) with \(2a=1\) **as integers/Booleans**, impossible; at T=1 take a=b=c=0. Add E1\((x^+,x^-,a)\) to force complementation. This is four positive clauses per variable. For every OR clause introduce three selectors \(z_\ell\) and its single E1 selector constraint. For each of its three literals add E1\((z_\ell,\text{complementary literal copy},s_\ell)\) with private slack. It asserts the implication \(z_\ell\Rightarrow\ell\), and every true OR admits a selector. This uses four clauses per OR, and all positive variables have at most six occurrences. The first-stage formula has \(m_0=4(M+N)=32M/5\) clauses. Any assignment with V first-stage violations yields a source assignment by reading its \(x^+\); every suspect variable requires a violated local variable-gadget clause and appears in at most five OR clauses. Every violated OR using only good variables requires a distinct violated OR-gadget clause. Thus \(\epsilon M\le5V\) in the soundness case.

To make this first-stage positive formula cubic **without losing the gap**, make three copies of every clause and replace each occurrence of a variable by its own occurrence vertex. Put those \(3d\) vertices for a variable of degree d in a cycle. For each consecutive pair \(v_i,v_{i+1}\) use fresh a,b and a new carry variable s, and the three clauses \(\mathrm{E1}(v_i,a,b),\mathrm{E1}(v_{i+1},a,b),\mathrm{E1}(s,a,b)\). They force both occurrences and s equal; a,b each appear in exactly three clauses. Each occurrence vertex now has degree three (original clause + two incident links). Each carry s has degree one. For each original variable, group its \(3d\) carries into triples. Use **two separate** copies of the six-clause 3-way equality verifier of [Moore–Robson, Fig.16](https://doi.org/10.1007/s00454-001-0047-6) on each triple. Explicitly for inputs \(a,b,c\) use fresh \(d,e,f,g,h\) and clauses \((a,d,e),(b,e,g),(c,g,h),(d,e,f),(f,g,h),(d,f,h)\). Its internal variables all have three appearances and each input one. It has a satisfying assignment at all-zero inputs (take d,g true) and at all-one inputs (take f true). Only this extension property is needed here; soundness uses the simpler pair links. Thus every carry now has degree three too. There are \(3m_0\) original-clause copies, \(9m_0\) cycle edges and \(9m_0\) carries, giving \(27m_0\) link clauses and \(36m_0\) cleanup clauses, in all \(m=66m_0\).

On any final assignment read an arbitrary single occurrence per first-stage variable. A variable with differing occurrences has a violated equality link in its own cycle. Any violated first-stage clause with only consistent variables requires all three copies to fail; clauses touching an inconsistent variable cost at most six per such variable. Thus if the final cubic formula has V' violations, the derived first-stage assignment has at most \(6V'\). Perfect completeness is preserved by construction, and soundness requires at least
\[
                          \epsilon m/12672
\]
violations in the cubic formula. This explicit regularization is gap-sensitive; it does not rely on gap hardness for planar instances.

### 2. Uniform field and rank gap in a symmetric affine residual

A cubic positive formula on m clauses has also m variables. Let \(v_i\in\{0,1\}^m\) indicate the three clause occurrences of variable i; write \(s_{ab}=|\{i:a,b\in\operatorname{supp}v_i\}|\) for \(a\ne b\). Each pair may share **more than one** variable. Use one Boolean control \(x_i\) per variable and exactly \(s_{ab}\) Boolean controls \(y_{ab,j}\) for each unordered pair \(a<b\). Define the m-square symmetric residual \(P\) as:
* constant diagonal \(-5\) and pair entry \(-s_{ab}\);
* add \(x_i v_i v_i^\top\) per i;
* add \(y_{ab,j}(e_a+e_b)(e_a+e_b)^\top\) per pair control.

Only pairs of clauses that overlap have nonzero offdiagonal entries; each row sees ≤6 such pairs with multiplicity (3 variables, 2 other occurrences each) and has total support ≤7. If the Boolean x assignment satisfies all clauses, set the \(s_{ab}\) compensators to the complements of the shared x variables, in any matching order. Then all offdiagonals vanish and each diagonal is \(-5+\sum x+2\sum(1-x)=1-\sum x=0\). Conversely, at any clause a with all incident offdiagonals zero, they enforce the **aggregate equalities over the data field**
\(\sum_j y_{ab,j}=s_{ab}-\sum_{i\text{ shared}}x_i\).
Summing these equalities into the diagonal gives \(P_{aa}=1-\sum_{i\in a}x_i\), irrespective of whether the pair has multiple shared variables or their sum wraps. For any characteristic different from two, the integers 0,2,3 do not equal 1 in the data field, so every violated clause has a nonzero row of P (either an offdiagonal error or this diagonal). This step works in characteristic 3 without imposing any false no-wrap requirement on the shared sums. It intentionally fails in characteristic two because \(3=1\).

A symmetric matrix with h nonzero rows and support at most 7 per row has rank≥h/7 over any field: a row basis must cover every nonzero column, and there are h such columns by symmetry. Thus the cubic gap implies
\[
                  \min_{x,y\in\{0,1\}} \operatorname{rank}_K P
                  =0\ \text{in YES},\qquad
                  \ge\epsilon m/88704\ \text{in NO},
\]
uniformly for \(\operatorname{char}K\ne2\).

### 3. Literal binary compression and explicit tensor sizes

Use the F398 all-field Boolean gate (seven sites, baseline cost3, allowed optimal diagonal 0/1) and the two-site fixed-diagonal gates whose internal offdiag c is 0 or1 (baseline cost0, preferred effective diagonal c, any other retained pays at least one, suppression at least two). The latter proof is the same as the zero case: in a fully retained two-port gadget, \(L-xuu^\top\) has offdiagonal \(c-x\); for x=c choose \(L=cuu^\top\). Arbitrary retained/suppressed states can be replaced at no net rank cost as in F397/F398.

To avoid any nonbinary input coefficients, compress a larger symmetric literal matrix \(B=\begin{psmallmatrix}L+\operatorname{diag}(b)&U\\U^\top&0\end{psmallmatrix}\) onto the kernel of \(U^\top\), exactly as in F398 but with m seeds. Here each left slot is a row of a matrix W of known integral coefficients in \(\{0,\pm1\}^m\), starting with the m seed rows \(e_a\). Every subsequent slot w is defined as minus a sum of distinct earlier slots using one fresh constraint column of U containing only 1's at the new slot and those earlier slots. U then has full rank 10m, \(W\) spans \(\ker U^\top\), and the same hyperbolic pivot proof gives
\[
            \operatorname{rank}B=20m+
              \operatorname{rank}\!\left(W^\top(L+\operatorname{diag}(b))W\right).
\]
Choose the following slots:
* m seeds \(e_a\) with diagonals **fixed to one**.
* m slots \(-v_i\) and \(\sum_{a<b}s_{ab}=3m\) slots \(-(e_a+e_b)\), all **Boolean**. Their outer products are the stated x/y contributions.
* For every pair multiplicity \(s_{ab}\), add \(s_{ab}\) fresh slots \(-e_b\), each with fixed-zero diagonal and one literal L edge to the seed \(e_a\). These edges contribute exactly the offdiagonal constants \(-s_{ab}\).
* For every seed add three more fixed-zero slots \(-e_a\) with one L edge each to the seed. Together with the seed's own fixed-one diagonal their diagonal contribution is \(1-6=-5\).

All slots after seeds use one fresh pivot constraint since each is directly a negative sum of a subset of seeds. There are 11m left slots and 10m right constraint slots, the latter with fixed-zero diagonals. Thus among 21m slots there are 4m Boolean and 17m fixed. The resulting graph of ports has literal 0/1 edges (including every incidence in U); replace each port by its gate. There are \(7(4m)+2(17m)=62m\) final physical modes, all concise of dimension 3: Boolean gadgets have no internal isolates, and both slots of any fixed gate with no internal edge have the original port's external incidence. Every original port has such incidence, by its defining column or its seed connections. The graph and sparse coefficient description have O(m) nonzeros (all local formula degrees and gadget sizes are bounded). F383 now gives exact border
\[
                               32m+2+\min_{x,y}\operatorname{rank}_K P.
\]
The rank gap is between YES value \(a_m=32m+2\) and NO value at least \((1+\delta)a_m\) with \(\delta=\epsilon/(34\cdot88704)\), since \(a_m\le34m\). Even a two-sided factor \(1+\eta\) estimate with \(\eta=\delta/4\) distinguishes the two: \((1+\eta)^2<1+\delta\). This is a field-uniform constant-factor gap on the specified sparse inputs; it is not hardness of approximating tensor entries in norm, hardness for ordinary/asymptotic rank, or a dense matrix multiplication statement.

### 4. Replay and matched prior

Run python3 f399-replay/verify_gap_compiler.py: 256 Moore–Robson states, 82,368 cubic clauses instantiated, 200 mutated decoding profiles, 12 literal graph supports (3,720 modes; 10,380 graph edges), 396 completion profiles including 20 satisfying zeros, and 1,980 exact full pivot-rank checks over Q and F3/F5/F7/F11. These finite checks test indexing and signs; the uniform gap uses the arguments above.

Ganz already proves exact NP-hardness for [complex three-way border rank](https://hexagonmath.org/pdf/2612.02001v1), including zero-one symmetric slices, and more strongly [minimal border rank of concise trilinear tensors](https://hexagonmath.org/pdf/2612.04058v1) over every algebraically closed characteristic. His [Corollary 19.5](https://hexagonmath.org/pdf/2612.02199v1#page=55) gives hardness for every fixed additive border-rank error in a different trilinear model; its multiplicative gap is for the minimum nonzero **matrix** rank in a slice space, not for border rank of the tensor. [Swernofsky (2018)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX-RANDOM.2018.26) concerns ordinary tensor rank. A further matched comparison is Ganz [Constant-factor hardness of complex tensor border rank, 2612.02657v1](https://hexagonmath.org/pdf/2612.02657v1) and [Finite tests..., 2612.05202v1, Thm. 10.1/Prop. 10.5](https://hexagonmath.org/pdf/2612.05202v1#page=65). They *already give multiplicative geometric border-rank hardness over C*, including the stronger fixed trilinear symmetric format and the cubic real gap in the latter. Prop. 10.5 even has the same diagonal-completion-with-deletions objective and a linear gap over C, with different gates and graph sources. This note's distinct scope is the exact CW dimension-three-local formula and its literal compiler uniform in every fixed non-two characteristic, not the general characteristic-zero approximation result. Smooth reduction mod two in that prior concerns its hypersurface, not a rank gap in characteristic two. No absolute novelty claim or public dissemination.
