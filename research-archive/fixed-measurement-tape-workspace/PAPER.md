# Exact workspace for fixed measurement tapes and hardness of output ordering

## Abstract

A streaming computation receives a prescribed sequence of linear measurements of an unknown vector and must emit prescribed linear outputs at their deadlines. Measurements can repeat or be linearly dependent, and outputs cannot be read back. We show that its exact carried workspace is computed by a suffix-basis rule: at each cut run greedy linear independence on the chronological suffix of both reads and writes, and count the writes admitted to the basis. The maximum over cuts is the workspace, and one realization attains every local minimum. A backward basis-exchange implementation computes the full profile in \(O(Ln^2)\) field operations for \(L\) events and input dimension \(n\). Over \(\mathbb F_q\), a \(D\)-dimensional carried state has whole-output success at most \(D/q^r\) at a cut of rank \(r\); this includes randomized finite-state programs and quantum programs with fixed measurement addresses. For coordinate rereads we give an alternative deadline-expiry formula and a complete polynomial parameterization of simultaneous minimum-rank coefficient flows. If the read and output schedule may instead be chosen, the optimal one-word read count for a given output order has a simple formula, but freely ordering outputs makes the decision problem NP-complete even for sparse invertible binary matrices. An application gives an exact memory oracle for a fixed native bilinear schedule with independent dyads, including unrolled Strassen schedules without spill.

## 1. Model and main theorem

Let \(x\in\mathbb F^n\). A tape of \(L\) serial events is fixed independently of \(x\). A read supplies the scalar \(g(x)\) for its specified linear form \(g\); each write must emit the scalar \(f(x)\) for its specified linear form \(f\) and index. Linear forms in distinct reads need not be independent, may repeat, and need not be coordinate functions. A supplied measurement is a primitive value on the tape; its cost of production from underlying coordinates is not assumed to be one raw read. The usual raw-input model is the special case \(g(x)=x_j\). Written values cannot be read back. There is no other writable, uncharged storage.

A cut is between events. Workspace is the dimension in field words of data carried across cuts. An immediate read port may expose one incoming scalar during an update, and a write consumes the emitted scalar without making a second retained copy. If physical register accounting charges incoming operands and arithmetic temporaries, our linear realizations use at most a constant number of additional words. The result is a nonuniform compilation theorem; a program may use data-independent precomputed coefficients. In finite-state variants all reusable input-dependent state and controls, including any readable clock information, are charged. In particular a program cannot leak data through its output sink to a later event.

Causal feasibility is necessary even with unlimited scratch: every output form must lie in the span of reads made before it. We assume this condition unless explicitly discussing an infeasible tape. Let \(r_t\) be obtained as follows. Scan the events after cut \(t\), starting with empty span. Whenever the next form is linearly independent of the preceding forms in this suffix, add it; count it only if its event is a write. Thus \(r_t\) is the number of write-tagged forms in the chronological greedy basis of the suffix.

**Theorem 1 (exact tape workspace).** The smallest carried state for a fixed causally feasible tape is
\[
                            \max_{0\le t\le L} r_t .
\]
There is one exact linear implementation whose state dimension at every cut \(t\) is at most \(r_t\). The lower holds also for fixed formal rational arithmetic schedules. All \(r_t\) can be computed in \(O(Ln^2)\) field operations.

**Theorem 2 (finite-state success).** Suppose \(\mathbb F=\mathbb F_q\), \(x\) is uniform, and the complete reusable state at cut \(t\) has at most \(D\) classical configurations, or occupies a \(D\)-dimensional quantum state. Then
\[
       \Pr[\text{all prescribed outputs correct}]\le
                              \min(1,Dq^{-r_t}).
\]
The tape is fixed in both models. In the quantum case each read has its fixed specified measurement address and supplies its scalar by a response operation; this is **not** an oracle lower bound for coherent address selection. Thus success strictly above \(1/q\) forces the exact same integer field-word optimum when the state size is bounded by \(q^S\). With \(s\) charged qubits the inequality is \(s\ge r_t\log_2q+\log_2p\) at success \(p\); we do not identify a fractional field-word charge with an architectural register.

### 1.1 Nested future read spans

At cut \(t\) let \(P_t\) be the span of past read forms. List future writes in chronological order \(f_1,\ldots,f_u\) (indices local to this cut). Let \(V_i\) be the span of reads after \(t\) and before write \(i\). Then \(V_1\subseteq\cdots\subseteq V_u\). A carried linear subspace \(U\subseteq P_t\) is sufficient, disregarding the space of later events, exactly when
\[
                             f_i\in U+V_i\quad(1\le i\le u).
\]

The key is a **hereditary extraction property**: from *any* sufficient \(U\) one can extract a sufficient subspace of dimension \(r_t\). For each \(i\), choose a representative \(b_i\in U\cap(f_i+V_i)\). If \(f_i\) modulo \(V_i\) is in the span of earlier \(b_j\)'s modulo \(V_i\), choose \(b_i\) as that combination, with no new dimension. Otherwise any admissible \(b_i\) is independent of the previous choices. Since \(b_j-f_j\in V_j\subseteq V_i\) for \(j<i\), every sequence of representatives necessarily gains a dimension at each of the forced indices
\[
              f_i\notin V_i+\operatorname{span}(f_1,\ldots,f_{i-1}),
\]
and the greedy representative selection gains at no other indices. This is the number \(r_t\) of independent write events in the scanned suffix. Causal feasibility makes \(P_t\) sufficient, so the minimum exists. This argument establishes minimum dimension for one cut and the stronger extraction from every feasible available space.

### 1.2 One implementation attains all cuts

Initially \(U=0\) is sufficient. On a read of \(g\), \(U+\langle g\rangle\) is sufficient at the next cut: the one newly supplied form has simply moved out of each future read span in which it was previously counted. On a write of \(f\), \(f\in U\) because its future read span is now zero. Emit it; \(U\) is still sufficient for remaining writes. Apply the extraction property inside the available space after either event. Induction constructs a single schedule attaining the local minima simultaneously.

The state consists of evaluations of a chosen basis of \(U\), not the full subspace description as runtime data; bases and transitions are precompiled. A linear map between state coordinate spaces can be realized by elementary in-place basis changes, combining the immediate input when appropriate, and discarding unused coordinates. Working memory is the maximum carried dimension plus constant transient overhead; the precomputation is polynomial-time Gaussian elimination, and we do not equate its work or workspace with that of execution.

Any linear realization has a sufficient subspace at each cut. For a fixed formal rational schedule, differentiate at the generic symbolic input. The causal read/write trace is unchanged, and derivatives of register contents form a linear realization of the same (linear) outputs on independent perturbation variables, with coefficients in the fraction field \(\mathbb F(x)\). Its state dimension is no greater than the original. The suffix ranks of the fixed forms are invariant under field extension. No evaluation at a finite-field point or uncontrolled denominator specialization is required.

### 1.3 Computing all suffix bases

Sweep the tape backward, maintaining the chronological greedy basis of the current suffix, extended to an invertible ambient \(n\times n\) basis with dummy columns, and maintain its inverse. For a prepended vector \(x_0\), compute its coordinates in this basis. If it has a nonzero dummy coordinate, it is independent of the suffix span, and replacing that dummy inserts it. If \(x_0\ne0\) is in the suffix span, replace the **latest** selected genuine column with nonzero coefficient in its basis expansion. Before that old column's date the new vector is independent of the selected earlier vectors; at that date the old and new accepted prefixes have the same span. All later greedy decisions therefore agree with the old suffix. Zero forms are ignored. This is the usual fundamental-circuit basis exchange in chronological form.

A single nonzero-pivot column replacement updates the inverse by elementary operations in \(O(n^2)\) time. Store chronological tags and whether each genuine column marks a write, and update the counted writes on insertions and losses. This gives all \(r_t\) in \(O(Ln^2)\) field operations (and \(O(n^2+L)\) compiler words, allowing storage of the whole profile), distinct from the workspace of execution or time to emit all state-update matrices.

### 1.4 Strong success bound: one decoding run

Fix a cut. Let \(A\) and \(B\) be the admitted read and write forms in its suffix greedy basis, with \(|B|=r_t\). Complete \(A\cup B\) to a basis of all input linear forms. Give a decoder the values of this basis except for \(B\) as side information, as well as the actual carried state at the cut. The unknown \(B\)-values are still uniform independent conditionally on that side information.

The decoder simulates the future tape once. A read form admitted to \(A\) is known. Every other read is a linear combination of **earlier** admitted read and write forms in the suffix scan. Its value is therefore available from side information and marked outputs already emitted in simulation. Capture each marked write value when it is produced. On any correct transcript this emulation supplies exactly the true readings and recovers every \(B\)-value. Incorrect simulated outputs may cause later divergence, but coupling until the first wrong output is sufficient: given an unchanged correct classical prefix, the fixed-address input channel at the next read is the genuine one. The argument uses one copy of the input-dependent state even for quantum execution. Earlier outputs are neither accessible to the original program nor needed by the decoder. Input-independent random seeds can be conditioned on; only data that really belongs to the carry may be used by the program across the cut.

Condition on side information and write \(u\in\mathbb F_q^{r_t}\) for the equiprobable missing tuple, \(\rho_u\) for its carried state. The decoder is a single classical decision channel or POVM on a space of dimension \(D\). For POVM elements \(E_u\), with possible failure,
\[
 \Pr[\text{recover }u]\le q^{-r_t}\sum_u\operatorname{tr}(E_u\rho_u)
                        \le Dq^{-r_t}.
\]
The last step uses \(\rho_u\le I\) and \(\sum_u E_u\le I\). A classical state is the diagonal special case. Whole correctness forces reconstruction success. This is stronger than summing separate one-symbol prediction entropies; it does not transform a coherent-address algorithm into a classical tape.

## 2. Repeated coordinate reads: expiration and all simultaneous minima

For a coordinate tape, every read of coordinate \(j\) starts an interval extending until its next read, or ending at a final sentinel. Intervals are active at cuts after their start and before expiry. Assign to each interval \(I\) a column profile \(v_I\) on the outputs after its start. The profile equals the physical target column on outputs **before** its expiry, and is free on later outputs. Before the first read the column is zero. At a cut active profiles restricted to future outputs form a matrix \(B_t\); the accrued vector is \(B_tx\). Rereading coordinate \(j\) adds the known difference of its two profiles times \(x_j\), and writing emits and drops the indicated row. Therefore these profiles realize workspace \(\max_t\operatorname{rank} B_t\). Conversely, replace repeated reads provisionally by separate formal symbols in any linear realization, then sum coefficients of equal-coordinate past occurrences at each cut; their collapsed ranks do not increase and produce such profiles.

At a cut order active intervals by **decreasing expiry**, with fixed global tie breakers. For interval \(I\), look at its physical column on the future outputs before it expires. Mark a rank increment if this prefix column is independent of preceding active columns restricted to the same prefix; those restrictions are fixed because preceding intervals expire no earlier. The sum of increments is the local smallest rank of \(B_t\), equal to \(r_t\) by Theorem 1 or by either local completion characterization.

There is also a direct construction of simultaneous **profile** minimizers. Process all intervals by decreasing expiry. While \(I\) is active, longer-lived preceding intervals can join but cannot expire before it, and its forced future prefix only shrinks. Thus its prefix dependence, once attained, persists until expiry. At the earliest dependent cut choose a witness combination of the already constructed preceding profiles there. Extend \(I\)'s free tail by that same combination. It remains valid for every later cut during \(I\); before this dependency cut independence holds on the already forced prefix. If no dependence arises within the chosen cut family, any free tail works. This constructs one joint completion minimizing all cut ranks, not merely the maximum.

It also parameterizes **all** joint minimum-rank profiles. At the earliest dependent cut, use the fixed basis of preceding intervals whose local increments are 1. Let \(P\) be its restriction to \(I\)'s forced prefix; choose \(\alpha\) solving the known system \(P\alpha=C_{\mathrm{prefix},j_I}\), and use that combination on the free tail. Solutions have \(\dim\ker P\) free coefficients. The basis is independent on all future rows at that cut, so distinct such coefficients give distinct tails; every optimal tail must arise this way. In the no-dependency case tail coefficients are arbitrary. Recursing gives a polynomial bijection from an affine parameter space of explicit dimension. Its inverse is polynomial as well: for each preceding basis column choose a fixed functional supported on that column's own forced prefix, annihilating all earlier columns and not its diagonal entry. On the chosen basis these form a triangular matrix with constant nonzero diagonal, admitting polynomial back-substitution to recover \(\alpha\), then its nullspace parameters. The **reduced** set of simultaneously minimal profiles is therefore isomorphic to affine space; no assertion it is affine *linear* in ambient profile coordinates or a claim about a scheme. Over \(\mathbb F_q\) this gives exactly \(q^{\text{dimension}}\) such profiles. Flows minimizing only peak rank can have greater than minimal rank below the peak at other cuts; their parameterization is not asserted.

The natural “charge each output coefficient to its latest available read” rule is not optimal. Read \(x_1,\ldots,x_n\), emit \(s=\sum_jx_j\). For \(i=1,\ldots,n\) reread \(x_i\), read fresh \(w_i\), emit \(s+w_i\). Finally reread and emit \(x_1,\ldots,x_{n-1}\). The \(2n\) requested rows form an invertible transform on \((x,w)\). Keeping \(s\) and one \(w_i\) uses at most two carried words. Under latest-read allocation the cut before the first write has past row forms \(\sum_{j>i}x_j\) for \(i=0,\ldots,n\), hence rank \(n\). The example does not reuse an emitted output via the sink; it retains a permitted state word.

## 3. Optimizing reads at one carried word

Now only reads of raw coordinates are available, and we are free to choose them. With given ordered nonzero output rows \(c_1,\ldots,c_m\), the exact raw reads at one carried word are
\[
      \operatorname{wt}(c_1)+
         \sum_{i=1}^{m-1}\min_{a\in\mathbb F}
                            \operatorname{wt}(c_{i+1}-a c_i).
\]
Zero output rows may be emitted at their specified positions without reads or state changes. At a nonzero write the one-dimensional retained linear state is in the line of the output row, or becomes zero thereafter. Until next write the program can only add the raw coordinates it rereads; the new row therefore differs from a scalar multiple of the old by a form supported on those coordinates. Initial cost is the first row's support. Formal rational arithmetic obeys the same lower by linearization; extending the field does not reduce a support minimum, since cancellations are possible only at ratios of fixed coefficients, with zero also an allowed reset. Conversely retain the preceding value, scale or reset it, and add each nonzero coefficient of the selected residual using one read at a time. This is why the strict read/write carried-port convention matters: an implementation cannot smuggle an unrelated persistent word through a simultaneous write/read. The finite-state and fixed-address quantum optimum with one word of dimension \(q\) and success above \(1/q\) is identical, by Theorem 2 and linear sufficiency for every chosen tape. For fixed output order this formula gives a polynomial-time exact optimum.

### 3.1 Free output order is NP-complete even for sparse invertible binary transforms

Given a simple undirected graph \(G\) on \(v\) vertices, choose \(d\ge\max\deg(G)+1\). Create one shared input coordinate per edge, used by its two incident output rows. Pad each graph row with private coordinates to weight \(d\), at least one private per row. Append the same \(d+2\) all-1 prefix coordinates to every graph row. Each graph row has weight \(W=2d+2\), and the Hamming distance between distinct graph rows is \(2d-2\) for adjacent vertices and \(2d\) otherwise. Over \(\mathbb F_2\), the one-word transition between them is this distance, since reset costs \(W\).

To force an invertible square matrix, designate one private coordinate per graph row. Append the unit row for every remaining coordinate, called a filler. This is an invertible block matrix when restricted to distinguished coordinates and their complement: graph rows have the identity on the distinguished coordinates, fillers zero there and identity on the complement. Each filler costs exactly one read after any distinct row (and one initially). Entering a graph row from a filler costs at least \(W-1\), and a common-prefix filler achieves \(W-1\) for any next graph row. Starting with a graph row costs \(W\).

In an arbitrary solution let \(s\) be the number of graph runs separated by fillers. Keep its graph subsequence, put every filler first with a common-prefix filler last, then emit the whole graph subsequence. It changes no filler cost, pays \(W-1\) once rather than at least \(s(W-1)\) for graph entries, and introduces at most \(s-1\) graph transitions of cost ≤\(2d\). Since \(W-1=2d+1\), this strictly improves any \(s>1\). Thus the optimum is
\[
 \#\text{fillers}+W-1+(v-1)(2d-2)
           +2\min_\sigma \#\{\text{consecutive nonedges along }\sigma\}.
\]
The explicit baseline without the last term is attainable iff \(G\) has a Hamiltonian path. An output permutation is an NP certificate: compute its exact cost by the formula before §3.1. This is a polynomial reduction to square invertible \(\mathbb F_2\) inputs.

The row-weight bound can be fixed at 12. Start with NP-complete planar cubic Hamiltonian circuit [Garey, Johnson and Tarjan, 1976](https://doi.org/10.1137/0205049). Replace a vertex by two copies each adjacent to its old neighbors, and attach one leaf to each copy. A Hamiltonian path must start and end at these two leaves, and merging the copies recovers a circuit, and conversely. Max degree becomes ≤4; choose \(d=5\). Filler rows have weight one. No bounded-*column* claim is intended (common-prefix columns may be dense). This is hardness of optimizing the order of an offline tape, not a result for adaptive addressing or hard instances asserted to be tensor powers.

## 4. Application: fixed native bilinear tapes

Consider a prescribed bilinear decomposition
\[
     F(a,b)=\sum_{\ell=1}^R w_\ell\,p_\ell,\qquad
     p_\ell=u_\ell(a)v_\ell(b),
\]
with linearly independent native dyad polynomials \(p_\ell\) and disjoint raw banks \(a,b\). A tape fixes raw reads, native product events (may recompute), and indexed final writes. Between gates only field-linear arithmetic with public constants is allowed; raw inputs are read-only and there is no external intermediate spill. Each product event uses its literal normalized A/B forms, up to prescribed nonzero constant scaling.

Introduce one abstract coordinate \(\tilde p_\ell\) per independent native dyad. Replace each product-ℓ event by two consecutive auxiliary observations \(u_\ell(a),v_\ell(b)\), then a supplied read of \(\tilde p_\ell\); final observations use the numerical decoder on these coordinates. Apply Theorem 1 to this augmented tape. It computes the exact carried state when the two immediate operand ports and immediate product response are excluded from *long-lived* state, or within a constant physical-register additive overhead.

For necessity, all actual intermediate values modulo public constants are in the linear span of the raw variables and the \(p_\ell\)'s. They are jointly independent as polynomials: the raw variables have degree one, each p has bidegree (1,1), and the dyads are independent. If the schedule is specified functionally over \(\mathbb F_q\), these polynomials have each individual variable degree ≤1, so reduced representations are still unique. Thus every actual register has a unique abstract linear form, and correctness of the *actual* operands requires the specified pure linear observations. Re-evaluation is a reread of the same abstract coordinate. For sufficiency, realize the linear tape and consume the two observed values on the immediate multiplication ports, supplying their product at the stipulated read. Operand observations are not external outputs or a separate writable buffer. Numeric dyad values need not be independent random variables: **no** use of Theorem 2's uniform abstract-input success bound is made in this application.

For standard Strassen, the seven base paired forms are independent: ordering 2×2 matrix entries row-major and using the seven pairs
\[
\begin{gathered}
 ((1,0,0,1),(1,0,0,1)),\quad((0,0,1,1),(1,0,0,0)),\\
 ((1,0,0,0),(0,1,0,-1)),\quad((0,0,0,1),(-1,0,1,0)),\\
 ((1,1,0,0),(0,0,0,1)),\quad((-1,0,1,0),(1,1,0,0)),\\
 ((0,1,0,-1),(0,0,1,1)),
\end{gathered}
\]
the 16×7 paired-column matrix has a unit minor (row indices \(0,8,3,12,7,9,6\), zero-based, with row \((i,j)\) at \(4i+j\)); the portable replay checks its exact determinant. Independence persists recursively: distinct root dyad coordinates are isolated by root linear functionals, and each associated child span has independent leaf dyads by induction; invertible physical gauges and nonzero rescalings preserve this. Thus the oracle applies to arbitrary fixed unrolled Strassen tapes and these variants. It does not choose an optimal tape, price optimized hidden spills, give a communication theorem for unrestricted MM, reduce product count, or predict hardware timing.

## 5. Relation to prior work

- [Dewilde and van der Veen, *Time-Varying Systems and Computations*](https://sps.ewi.tudelft.nl/pubs/dewildeveen98kluwer.pdf) identify state dimensions with Hankel past/future ranks for a fixed causal operator. In the present problem supplied measurements may repeat and be linearly dependent as forms on one input, so choosing the effective operator and causal carry requires the nested-availability argument.
- [Epperly, Govindarajan and Chandrasekaran, *Minimal Rank Completions for Overlapping Blocks*](https://doi.org/10.1016/j.laa.2021.06.011) already prove simultaneous minima and describe the affine space of optimizers for overlapping triangular cut blocks sharing one unknown bottom-left block. The repeated-coordinate version above has many free profile tails with different expiries; the single unknown-block pattern is an initial cohort whose first expiration lies after the designated cuts but before the last unknown-block outputs. Simultaneous rank completion as a notion, and the fixed-cut triangular rank step, are not new.
- [Lee, Dimakis and Heath, *Index Coding with Coded Side-Information*](https://arxiv.org/abs/1501.00077) give the closely related minrank formulation for prescribed linear side information; [Bar-Yossef et al., *Index Coding with Side Information*](https://webee.technion.ac.il/people/zivby/papers/indexing/indexing.focs.pdf) establish graph-based rank and acyclic recovery principles. The local quotient condition here is a nested coded-side-information problem. The chronological nesting permits the stronger parent-subspace extraction, thus a common realization over all cuts and a one-shot success estimate specific to this tape. [Kashyap](https://doi.org/10.1137/070691152) relates code trellis complexity to matroid pathwidth in a different positional state model.
- [Tompa](https://doi.org/10.1016/0022-0000(80)90056-2) studies algorithm-independent algebraic time–space tradeoffs; [Boyar, Matthews and Peralta](https://doi.org/10.1007/978-3-540-85238-4_13) price the number of linear operations without a one-word carried-workspace model. Hamming tour formulations for ordering known bit vectors predate this work; see [test-vector ordering](https://www.cs.york.ac.uk/rts/docs/SIGDA-Compendium-1994-2004/papers/2004/glsvlsi04/pdffiles/p096.pdf). Our one-word characterization accounts for reset transitions and arbitrary formal arithmetic, and the hardness construction makes the target invertible, while the general fixed-tape optimization remains polynomial-time. No claim is made that the Hamming tour embedding itself is new.

## 6. Portable checks

The accompanying standard-library replay verifies suffix rank against exhaustive small-field subspace dynamic programming, the backward-update basis against direct scans, exact count and width of simultaneous expiry profiles against exhaustive finite tape flows, the native unit minor, and small graph instances of the one-word square reduction. It is an exact regression check, not an experimental performance result or a substitute for the proofs.
