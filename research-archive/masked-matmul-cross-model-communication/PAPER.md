# Edge partitions and the communication of masked matrix multiplication

## Abstract

We characterize the communication cost of computing any prescribed set of entries of an ordinary matrix product, with independent dense input variables. The characterizing quantity is a bipartite graph partition: partition the requested edges into groups of bounded size and sum their numbers of incident rows and columns. Two incomparable algorithmic models give nearly the same answer. For literal coordinate products with arbitrary linear re-synthesis, arbitrary product repetition, and arbitrary intermediate spills, the graph cost is optimal to within an absolute factor. For arbitrary formal rational computation without intermediate spills or output readback, it is optimal to within a logarithmic factor; this model need not use native products or even bilinear intermediate operations. In sufficiently small space the latter reduction separately preserves the two input read counts. A finite-field version applies to arbitrary bounded-error adaptive classical and quantum querying, with coherent addresses within either classically selected input bank and with a precisely charged reusable state. For tensor powers of any fixed mask we evaluate the resulting incidence-cost frontier by a single-letter conditional entropy program and give a uniform subexponential-preprocessing, output-size partition generator. These results concern communication and query counts, not a simultaneous fast-arithmetic work bound or a new matrix multiplication exponent.

## 1. Models, graph cost, and statements

Let \(G\subseteq X\times Y\) be a known nonempty bipartite edge set, with \(P=|G|\). Discard isolated vertices. The desired outputs are
\[
                  C_{xy}=\sum_{j=1}^K A_{xj}B_{jy}\quad ((x,y)\in G),
\]
where \(A\) and \(B\) have independent scalar variables over the coefficient field. The same positive inner width \(K\) is used for every edge. For a partition \(\mathcal P\) of \(G\) into nonempty edge groups define
\[
 c_A(\mathcal P)=\sum_{H\in\mathcal P}|\pi_X H|,
 \qquad
 c_B(\mathcal P)=\sum_{H\in\mathcal P}|\pi_Y H|,
 \qquad
 g_m(G)=\min_{\substack{\mathcal P\\ |H|\le m\; (H\in\mathcal P)}}
                   \big(c_A(\mathcal P)+c_B(\mathcal P)\big).
\]
Here \(m\ge1\) is integral. Write \(R_A(\mathcal P)=K c_A(\mathcal P)\), \(R_B(\mathcal P)=K c_B(\mathcal P)\) for the corresponding raw read charges. Splitting each \(cm\)-edge group into at most \(\lceil c\rceil\) groups of size at most \(m\) increases each incidence sum by at most \(\lceil c\rceil\). Thus constant-factor rescaling of group capacity changes the optimum by only a constant factor.

The following elementary physical upper applies throughout the paper. Keep \(|H|\) output accumulators for a group \(H\); for each inner coordinate load each of its \(A\) rows and \(B\) columns just once, update the edges of \(H\), and discard those inputs. After all inner coordinates emit the entries of \(H\) and go to the next group. This schedule uses at most \(3m+O(1)\) carried field words, performs exactly \(R_A\) and \(R_B\) raw reads and \(P\) final output emissions, and requires \(O(KP)\) ordinary scalar arithmetic. It uses no intermediate slow storage and evaluates each literal coordinate product once. The graph partition is allowed to be precomputed from the public mask. We do not assert that computing an optimal partition of an arbitrary externally supplied graph takes polynomial time.

We distinguish the lower-bound models.

**Literal-product spill model.** Initially raw inputs are in slow memory and final outputs must be stored there. Every multiplication of two input-dependent values is a prescribed oriented coordinate product \(A_{xj}B_{jy}\) for an edge of \(G\), possibly with known nonzero scaling. Arbitrary field-linear recombination, arbitrary repetition of prescribed products, and arbitrary slow intermediate stores and reloads are permitted. There are \(m\) carried fast field words. Charge all raw and intermediate reads and writes and final stores; their total is \(Q_{\rm lit}\). Fixed scalar straight-line tapes and exact formal output equality are required, not identities valid merely on finite-field points. No packed scalars, uncharged control or other input-dependent product is allowed.

**Unrestricted rational no-spill model.** Raw inputs are read-only, and each required physical output is emitted once to an inaccessible write-only sink. There is no other accessible intermediate storage. The fixed formal tape can perform arbitrary rational scalar arithmetic with nonzero formal denominators, in any output order and with arbitrary raw rereads. Only carried input-dependent field scalars (at most \(m\)) and immediate serial read/write ports are available. Let \(Q_A,Q_B\) count raw read events, including repetitions, in the respective banks. Total movement cost here is \(Q_A+Q_B+P\). Physical transient register conventions change the capacity by an absolute additive or constant factor. In particular the output sink cannot be used as a second state bank.

The models are incomparable. In the first model the arithmetic products are restricted but spill is unrestricted; in the second the arithmetic is unrestricted but spill forbidden.

**Theorem 1 (arbitrary masks, finite formal bounds).** Absolute constants, independent of \(G,K,m\) and the coefficient field, satisfy
\[
 Q_{\rm lit}\ \ge\ c\big(P+K g_m(G)\big).
\]
The graph schedule above attains \(P+K g_m(G)\) with constant memory slack. For every unrestricted rational no-spill tape there exists a mask partition of group size \(O(m+1)\) satisfying simultaneously
\[
 R_A\le C\big(Q_A\log(P+2)+P\big),\qquad
 R_B\le C\big(Q_B\log(P+2)+P\big).
\]
If \(m\le K/C_1\) for an absolute constant \(C_1\), both additive \(P\) terms can be removed. The graph schedule supplies the converse upper. In particular the no-spill total cost is at least \(c'(P+K g_m(G))/\log(P+2)\). The optimum costs in the two different models match within logarithmic factors and absolute memory rescaling; the first has a constant-factor characterization.

We also consider finite-field **query** programs over \(\mathbb F_q\), succeeding on each input with fixed probability \(p>1/q\). All reusable classical and quantum state has combined dimension at most \(q^m\) (thus a qubit budget \(s_{\rm bit}\) corresponds to \(m=s_{\rm bit}/\log_2 q\)). Raw query calls may have arbitrary coherent addresses within their chosen bank. The identity of the bank is public/fixed or a classical measured decision; the two bank query budgets are worst-case counts along branches. There is no coherent superposition between differently charged banks in this model. Operations between queries can be arbitrary; previous output records and other intermediate storage are not accessible. All reusable input-dependent controls, indices, and auxiliary entanglement are charged. The algorithm's continuation is specified by its charged state and a public query index, or we explicitly account for the logarithm of the number of possible public time indices. In particular arbitrary input-dependent elapsed time is not a free register.

Let \(T_0\) bound the possible public indices for starting a segment (e.g. one plus the total query budget in a query-index model), and put
\[
                 \ell_m=\lceil m+\log_q(16T_0/p)\rceil+1.
\]
Write \(\ell_m\) for the effective memory, not for the inner width. It is different from the number of local code constraints used later.

**Theorem 2 (finite-field query version).** Suppose \(K\ge8\), \(\log_q\max(|X|,|Y|)\le K/64\), and \(4q^{-K/8}<p/16\). The partition conclusions of Theorem 1 for the unrestricted no-spill model hold for bounded-error query algorithms, with \(O(\ell_m)\) group capacity, the no-additive-\(P\) regime \(\ell_m\le K/C_2\), and the corresponding query-only lower on \(Q_A+Q_B+P\). The upper is an exact ordinary classical graph schedule, with the usual additional charged loop-index words \(O(\log_q(|X|+|Y|+K+2))\). In particular at polynomial resource exponents, the logarithmic state overhead is subpolynomial. Bounds on worst-case expected queries can be converted to branch caps by stopping at sufficiently large constant multiples of their expectations, losing less than \(p-1/q\) in success by Markov's inequality; use the resulting success \(p'>1/q\) in the rigidity failure and logarithmic state hypotheses.

The hypotheses about public/charged state and the absence of spill are essential. This is not a quantum lower bound for coherent bank selection or coherent external quantum storage. A formal rational program over a finite field and a finite-state program correct on all field elements are different models; Theorems 1 and 2 have separate proofs.

For powers of a fixed mask we will give an exact single-letter evaluation of the graph cost (and more generally of both incidence sums) in §5. A separately priced dense rectangular example is given in §6.

## 2. Determinant routing for repeated literal products

Normalize the tape's individual transfer/register conventions by absolute constant slack. Cut into at most \(Q_{\rm lit}/m+1\) epochs of at most \(m\) transfers. Let \(f_e,w_e\) be incoming reads and outgoing writes of epoch \(e\).

Give every occurrence of a literal product its own formal marker. All intermediate linear computations and transfers propagate these markers linearly; replacement of a later literal product uses its own fresh marker, regardless of earlier evaluations. Substituting the actual oriented monomial values for all markers recovers the actual tape. This is not an assertion that the symbolic marker lift would compute consistent literal operands if they were multiplied as fake inputs: the prescribed native product events are reset to their formal occurrences.

For each inner lane \(j\) and epoch \(e\), let \(D_e(j)\) be the \(P\times P\) matrix of contributions of the epoch's occurrence markers to the final outputs, restricting to lane \(j\) and summing all repeated occurrences of a single edge into its single column, including their known scales. Distinct formal coordinate monomials at different edge/lane labels are linearly independent. Exactness therefore gives
\[
                         \sum_e D_e(j)=I_P
                         \quad\text{for each }j.
\]
The epoch's own markers are absent at entrance, and all their influence leaves through at most \(m\) departing carried words and \(w_e\) writes, including any final stores. Subsequent marker propagation is linear. Thus
\(\operatorname{rank}D_e(j)\le m+w_e\le2m\).
Its nonzero columns can only be actual literal edge labels evaluated in that epoch and lane.

Let \(a_{ej},b_{ej}\) be the numbers of distinct pure raw row and column coordinates used as literal operands at lane \(j\) in epoch \(e\). Project each entering or read word onto the degree-one raw input sectors in its actual symbolic polynomial. The literal products introduce no new degree-one component, and every pure operand used is in the span of these entering and read degree-one forms. Coordinates for different lanes and different banks are independent and disjoint. Consequently
\[
                        \sum_j(a_{ej}+b_{ej})\le m+f_e\le2m.
\]
This accounts for arbitrary intermediate coding and recomputation, rather than assuming the operand coordinates were stored literally.

**Determinant routing lemma.** If square matrices \(D_e\) on the same column labels sum to an invertible matrix, multilinearity in columns expands
\[
  0\ne\det\Big(\sum_e D_e\Big)
       =\sum_{h:[P]\to\{\text{epochs}\}}
                         \det\big[D_{h(c)}[:,c]\big]_{c=1}^P .
\]
Some summand is nonzero over any field. Assign edge \(c\) to its chosen epoch \(h(c)\). The chosen columns are globally independent, so each assigned subcollection in an epoch is independent in its own \(D_e\). In particular its members are nonzero actual supported columns and its cardinality is at most \(\operatorname{rank}D_e\). This handles arbitrary repeated contributions and their cancellations without attributing a whole decoder column to a single actual evaluation.

Apply the lemma separately for every \(j\). The assigned edges in epoch \(e\), lane \(j\), are at most \(2m\) in number. Divide them into at most two nonempty groups of size at most \(m\). Each group's endpoint sum is at most \(a_{ej}+b_{ej}\). For each \(j\) these groups partition all of \(G\), so summing the grouping lower over lanes and epochs yields
\[
                 K g_m(G)\le2\sum_{e,j}(a_{ej}+b_{ej})
                           \le4(Q_{\rm lit}+m).
\]
If \(m\le P\), the \(P\) compulsory final writes absorb the additive \(m\); if \(m>P\), the entire graph fits one group and \(g_m(G)=|X|+|Y|\), so compulsory raw reads alone give this part of the bound. Adding the output floor proves the native statement of Theorem 1.

The determinant choice is per lane; no simultaneous joint output rank or capacity across all chosen lanes is needed. It gives an integral partition, not a relaxation or a set-cover approximation. The argument does not apply to nonliteral coded factors supported on many edges just because an operand span has small rank: endpoint cardinalities of the selected nonzero coordinate columns could then be much larger than the operand rank. It is the literal-model restriction that justifies the endpoint charge.

## 3. Arbitrary rational no-spill computation

Consider any chronological interval emitting a specified subset \(O\) of the physical outputs. Its counts of distinct indicated output columns by row are \(o_i\). Let \(p_i\) be the number of distinct A coordinates read in that row in this interval; let \(q_A,q_B\) be the interval's total raw reads including repetitions.

Work over the generic field of rational functions in the independent primal input entries (so even over a finite coefficient field, no actual full-spark specialization is assumed). Fix B for the derivative and vary only A entries not directly read in the interval. Any of these entries may have been used before the interval. The chain rule says every selected output differential in the interval is in the span of at most \(m\) entering-word differentials, since all newly supplied raw values have zero derivative in these directions. The original denominators are nonzero rational functions, so the differentiation is valid in every characteristic. Written outputs cannot serve as state.

For target row \(i\), its actual differential on its unread-in-this-interval A entries is a submatrix of generic \(B^\mathsf T\), with rank \(\min(o_i,K-p_i)\). Each relevant maximal minor is nonzero because one of its matching monomials has unit coefficient and distinct indeterminates. Different physical rows give disjoint output groups and input variables. Therefore
\[
                  \sum_i\min(o_i,K-p_i)\le m.               \tag{2}
\]
Call a row light if \(p_i<K/2\). Put \(L=2\max(1,m)\). For light rows (2) implies
\[
                  \sum_{\text{light }i}\min(o_i,K)\le L.
                                                                  \tag{3}
\]
The transpose argument gives the same bound on light columns, using B read counts.

Keep all read-heavy rows plus light rows having \(o_i\ge K\). There are at most \(2q_A/K\) of the first kind and \(L/K\) of the second, and the discarded rows have at most \(L\) selected outputs in total. Keep analogous columns. Their intersection contains all but at most \(2L\) of the interval's selected edges, with incidence charges bounded by \(2q_A+L\) and \(2q_B+L\). When the interval has at most \(K\) selected outputs and \(L<K\), the extra high-degree light rows/columns cannot occur by (3), so the additive \(L\) can be removed.

Apply this to an arbitrary **deterministic** subset \(H\subseteq G\). In the original fixed tape ignore other output writes; no computations or raw accesses need change. Divide its chronological writes in \(H\) into intervals of \(e=\lceil8L\rceil\) selected final outputs. For each full interval group the retained intersection, leaving discarded selected edges unassigned. Assign a final partial interval of fewer than \(e\) outputs in one group. Every active row of the graph genuinely requires all its \(K\) original A entries to be read somewhere, and every active column all its B entries: formal independence would otherwise make some target independent of an indeterminate on which it depends. Therefore the partial group's incidence charges are at most \(Q_A,Q_B\).

The remaining mask subset has at most \(|H|/4\) edges; all newly formed groups have size at most \(e\). This round charges respectively \(O(Q_A+|H|)\) and \(O(Q_B+|H|)\), and charges only \(O(Q_A),O(Q_B)\) when \(e\le K\). Repeat the argument on the remaining subset until everything is grouped. Since each subset is fixed independently of raw values, arbitrary rational mixed carry across original tape intervals has already been accounted for by (2). There are \(O(\log(P+2))\) rounds, and the total remaining-mask sizes over rounds sum to \(O(P)\). This proves the claimed separate-bank graph cover bounds. In the small-memory regime the additive \(P\) disappears. At high memory it cannot in general be discarded from separate pure reads, because keeping a raw row may allow many outputs with almost no further reads of that bank.

The recurrence here is a proof of an offline edge partition; it does not rerun original arithmetic to obtain outputs or suppose that partition optimization can be solved in polynomial time.


## 4. Adaptive finite-field queries and a Fourier-list entropy bound

We prove Theorem 2. Unlike the preceding formal proof this applies to arbitrary pointwise finite-state computation, including quantum queries. The independent random input distribution is uniform over the chosen field matrices.

### 4.1 A uniformly low-list-size property

Put \(\delta=1/128\) and \(d_0=\lfloor K/4\rfloor\). For any subset of \(t\le d_0\) columns of the uniform random matrix B, set \(d=\lceil t/4\rceil\). Consider the bad event that there exist \(d\) independent coefficient vectors over \(\mathbb F_q\) on this column subset, all of whose resulting combinations have physical Hamming weight at most \(\lfloor\delta K\rfloor\).

For fixed columns and fixed independent combinations, the resulting \(d\) vectors are jointly independent uniform vectors in \(\mathbb F_q^K\): each of the \(K\) independent original rows is mapped by a rank-\(d\) linear map. For one uniform vector the small-weight probability is at most \(q^{-7K/8}\), since
\[
  \sum_{i\le\delta K}\binom Ki(q-1)^i
          \le q^{K(H_2(\delta)+\delta)},\qquad
  H_2(1/128)+1/128<1/8.
\]
There are at most \(|Y|^t q^{td}\) choices of the subset and combinations. Because \(t\le K/4\), \(d\ge t/4\), and \(|Y|\le q^{K/64}\), the union bound for each \(t\) is
\[
                  q^{Kt/64+td-7Kd/8}\le q^{-Kt/8}.
\]
Summing over \(t\) gives failure at most \(2q^{-K/8}\). The same statement for subsets of rows of A follows by transpose. Call the two matrices good if neither failure occurs.

On a good matrix let \(E_0\) be the span of any such \(t\)-column subset. Its dimension \(D_0\) is at least \(t-d+1\ge3t/4\), since kernel coefficient vectors would otherwise give the forbidden independent low-weight combinations. Moreover **every affine coset** of \(E_0\) contains at most \(q^{d-1}\le q^{t/4}\) vectors of weight strictly less than \(\delta K/2\). Indeed, more than \(q^{d-1}\) such points would have affine-span dimension at least \(d\). Choose \(d+1\) affinely independent light points. Their differences from one of them are independent vectors in \(E_0\) of weight less than \(\delta K\); any coefficient preimages of these independent differences are independent. This contradicts the good property. This uniform affine-list bound does not assert full independence of all large selected subsets over a small field; rank-deficient column subsets are allowed.

### 4.2 Local Fourier success bound

Consider a segment starting independently of the input, with caps \(t_A,t_B\) on the two bank query counts. Keep its emitted output record in a proof-only inaccessible environment. If at least \(e\) distinct valid selected output indices are emitted, select the first \(e\); otherwise this event fails. Start the inaccessible input-oracle registers in the uniform coherent superposition of actual input values: correctness is diagonal in this basis, so probabilities equal those for a uniform classical input. Initially the input Fourier frequency is zero. After at most \(t_A,t_B\) calls, the state in the conjugate/additive-character (input Fourier) basis is supported on joint frequencies whose A and B Hamming weights are at most these respective caps. One additive query changes the character at at most one coordinate of the chosen bank, even when its address is coherently superposed; input-independent local operations do not change these frequency supports. For measured adaptive bank choices the same induction holds in each purified classical branch. Summing branch components preserves support. Independent mixed starting states can be purified or averaged.

Project onto a definite output record, fixing its prescribed \(e\) output indices \(O\) and values. Fix B to a good actual matrix. These projections on separate registers cannot enlarge the Fourier support in A. In row \(i\), select \(t_i=\min(o_i,d_0)\) of the stated output constraints. Their row-code span \(E_i\) has dimension \(D_i\ge3t_i/4\) and the uniform affine-list bound just proved. If the selected affine constraints are inconsistent, this component's probability of correctness is zero. Otherwise set \(E=\bigoplus_i E_i\), of dimension \(D=\sum_i D_i\).

In the actual A basis, simultaneous correctness of these selected linear constraints is an orthogonal projector onto an affine solution set. In the A Fourier basis it acts separately on cosets of \(E\), where each nonzero block has rank one with entries of magnitude \(q^{-D}\) and phases given by the affine shift. This follows by the additive-character sum over the nullspace of a linear map; over nonprime fields use the nondegenerate trace pairing. On compressing this projector to a prescribed frequency support, the norm on one coset is its retained cardinality divided by \(q^D\). Therefore the maximum success fraction on our Fourier support is at most
\[
            \max_{\text{cosets }V\text{ of }E}
                   \frac{|V\cap\{z:\operatorname{wt}(z)\le t_A\}|}{q^D}.
                                                                  \tag{4}
\]
The bound holds for vector-valued amplitudes as well, because the projector acts on the input factor and as the identity on the other registers.

Here is the useful entropy consequence of (4). If this fraction exceeds \(q^{-L}\), take \(Z\) uniform on the successful coset intersection. Its base-\(q\) entropy exceeds \(\sum_i D_i-L\). A row of \(Z\) is heavy if its physical weight is at least \(\delta K/2\). In expectation at most \(2t_A/(\delta K)\) rows are heavy. Hence the set \(H_A\) of rows whose heavy probability exceeds \(1/64\) has size at most \(C_0t_A/K\), where \(C_0=128/\delta\).

For a selected row not in \(H_A\), its light list has at most \(q^{t_i/4}\) choices and its full affine row-code coset has \(q^{D_i}\) choices. If its heavy probability is \(\eta_i\le1/64\), the row entropy is at most
\[
 H_2(1/64)+(1-\eta_i)t_i/4+\eta_i D_i
           < t_i/2\le D_i-t_i/4,
\]
using \(t_i\ge1\); base-\(q\) binary entropy is no larger than binary entropy. For exceptional rows use entropy at most \(D_i\); rows with \(t_i=0\) are deterministic in the coset. By entropy subadditivity the coset fraction \(>q^{-L}\) thus requires a set of rows satisfying
\[
        |H_A|\le C_0t_A/K,\qquad
        \sum_{i\notin H_A}\min(o_i,d_0)<4L.             \tag{5}
\]
There is a symmetric consequence on fixing good A and studying B Fourier support.

If both (5) and its column analogue can hold for the index set \(O\), keep the heavy sets and the remaining rows/columns of degree at least \(d_0\). There are fewer than \(4L/d_0\) extra rows and extra columns, and dropping the others loses fewer than \(8L\) outputs. Thus at least \(e-8L\) output edges must be in a rectangle of size bounded by
\[
       (C_0t_A/K+4L/d_0)(C_0t_B/K+4L/d_0).             \tag{6}
\]
If one side's (5) cannot hold, use that side's Fourier bound (4), projecting the opposite bank onto its good actual matrix values. This choice of side depends only on the fixed output index set and query caps, not on the unknown matrices. Summing squared norms over those opposite-bank values and over the orthogonal output records proves: when **no** permissible \(e\)-edge output set admits both heavy sets in (5), the independently started segment's probability of its \(e\) selected outputs being correct and both input matrices good is at most \(q^{-L}\). There is no union bound over possible output labels or sets of heavy rows. Variable output order is permitted.

A further useful case is \(e\le d_0\) and \(t_A\le K/(2C_0)\). Here \(H_A\) is empty and the row mass sum in (5) is exactly \(e\); thus for \(e\ge4L\) the same local success bound holds irrespective of the B budget. The symmetric single-bank statement holds too.

### 4.3 Actual carried state and graph extraction

For an actual fixed input a carried density operator (possibly subnormalized on the event that this is a segment start) is bounded by the identity. Relative to the independent maximally mixed entrance state this can increase any success probability by at most \(q^m\). Previously emitted records are inaccessible and can be traced out; the simulated future needs no copy of them. At a public possible start index define the segment to stop immediately on reaching either of two prescribed bank caps, or when the computation ends. For measured adaptive banks, this is a proof counter initialized at zero and the purified branches obey the caps; idle padding causes no new frequencies. It does not expose a store or an input-dependent continuation index outside charged controls. A deterministic program index or fixed public query slot is allowed as specified in §1. Union over the \(T_0\) possible starts, with \(L=\ell_m\), absorbs the factor \(q^m\): probability of some such large correct segment on good matrices is at most \(T_0 q^{m-L}<p/16\) if the local criterion fails. Bad matrices add probability at most \(4q^{-K/8}<p/16\). Hence if every correct execution must have one such segment, the criterion cannot fail.

Fix any deterministic current subset \(H\subseteq G\), not chosen from measured inputs, of size \(p_H\). Set \(e=\lceil32L\rceil\). If \(p_H\ge16e\), use caps
\[
 t_A=\max(1,\lceil 8eQ_A/p_H\rceil),\qquad
 t_B=\max(1,\lceil 8eQ_B/p_H\rceil).
\]
Cut actual execution after reaching either cap, starting the next segment there. Along every branch the segment count is at most \(Q_A/t_A+Q_B/t_B+1\le p_H/(4e)+1<p_H/e\). Correctness of all entries of \(H\) requires a segment with at least \(e\) correct \(H\) entries. Other outputs are ignored by the proof. By the preceding probability argument there must therefore exist a deterministic \(e\)-edge subset \(O\) of \(H\) admitting both heavy sets (5). This is an existence conclusion about the known graph, not information recovered from the unknown execution.

Keep the rows and columns as in (6). The resulting group \(F\) of edges of \(H\) contains between \(e/2\) and \(e\) edges, and its raw incidence charge in each bank is respectively
\[
   O(eQ_A/p_H+L),\qquad O(eQ_B/p_H+L),
\]
since \(K/d_0\le 8\). If \(e\le d_0\), no extra high-degree clipped rows can occur: their contribution \(d_0\) would violate the \(4L\) outside mass cap. Hence the additive \(L\)'s are not needed. In the sufficiently small \(L/K\) regime, \(K\ge2C_0\); a nonempty group then forces each \(t_i\ge K/C_0\ge2\), so ceiling \(+1\) can be absorbed by at most twice its respective query-cap expression.

Remove this deterministic group and repeat on the smaller \(H\). There is no union over adaptively selected subsets of raw input: for **each fixed** mask subset the independent existence argument just given applies. The sum of \(e/p_H\) is \(O(\log(P+2))\), since each removed group contains between \(e/2\) and \(e\) edges. The additive \(L\) per group sums to \(O(P)\). If \(p_H<16e\) first, assign the remainder in at most sixteen \(e\)-sized groups.

To account for their incidence cost we use the compulsory separate query floors. Specialize the opposite bank to all ones and take one correct requested output in each active row; the sum of those outputs reveals the sum of all \(K|X|\) active A entries. For uniform A the sum defines one linear constraint whose frequency row code has nonzero codewords of Hamming weight \(K|X|\). If \(Q_A<K|X|/2\), each coset meets the supported frequency ball in at most one point. Formula (4) applied to the full execution gives success at most \(1/q\). Worst-case success of the original problem specifically includes this specialization. Thus \(Q_A\ge K|X|/2\), and similarly \(Q_B\ge K|Y|/2\). These floors concern separately charged worst-case resources, not claiming every actual input with zeros incurs all such reads. Each final group's incidence charges are within constant factors of these bounds.

The resulting partition proves Theorem 2. Its graph upper is exactly the same ordinary tile implementation as in §1. No coherent quantum slow store or uncharged external side information was used.


## 5. Exact incidence exponents for powers of a fixed mask

The graph characterization above is finite and applies to arbitrary masks. We now evaluate its exponent and give a uniform partition compiler for tensor powers. Fix a nonempty finite mask \(\Omega\subseteq X_0\times Y_0\); an edge label \(Z=(X,Y)\) is its endpoint pair. At depth \(k\) the mask is \(\Omega^k\). Write \(h_0=\log|\Omega|\), with natural logs in all entropy and exponent formulas in this section and §6. Inner width \(K_k=\exp(kb+o(k))\) may vary independently, and carried workspace is \(\exp(ks+o(k))\).

First consider a purely graph problem: partitions of \(\Omega^k\) into groups of size at most \(\exp(ks+o(k))\) with total row and column incidences of exponent \(r_A,r_B\), respectively. Exponents are infimal, allowing arbitrary fixed positive exponent slack in all upper budgets, or equivalently suitable diagonal limits.

**Theorem 3 (single-letter incidence region).** The complete region is the set of pairs \((r_A,r_B)\) such that for every probability law \(q_0\) on \(\Omega\) there is an auxiliary \(U\), with \(Z\sim q_0\), satisfying
\[
 \begin{split}
      H(Z\mid U)&\le s,\\
      I(Z;U)+H(X\mid U)&\le r_A,\\
      I(Z;U)+H(Y\mid U)&\le r_B .
 \end{split}                                                     \tag{7}
\]
It suffices to take \(|U|\le |\Omega|+3\). The last two expressions also equal \(H(q_0)-H(Y\mid X,U)\) and \(H(q_0)-H(X\mid Y,U)\). This is a common-description Gray–Wyner rate region with a constraint on the residual edge entropy and with the private rate for each endpoint added to the common rate. The information-theoretic rate region itself is classical; here it evaluates the two *sums* of distinct endpoint incidences of the edge grouping problem.

The exact tile partition generator can be chosen uniform with preprocessing and metadata \(\exp(o(k))\) and total enumeration \(|\Omega|^k\exp(o(k))\) elementary index operations.

### 5.1 Lower on the incidence sums

For an exact empirical type \(q_k\), restrict any partition to its type class \(T_{q_k}\), dropping empty parts. Both incidence sums can only decrease. Let \(Z^k=(X^k,Y^k)\) be uniform on this type and \(U\) its group (a deterministic function of \(Z^k\)). The support size of \((U,X^k)\) is exactly the restricted row-incidence sum; therefore
\[
   \log c_A\ \ge H(U,X^k)
                =H(Z^k)-H(Y^k\mid X^k,U).
\]
For \(c_B\) interchange the endpoints. By the chain rule,
\[
   H(Y^k\mid X^k,U)
       \le \sum_{j=1}^k H(Y_j\mid X_j,U,Z_{<j}),
\]
because the chain term on the left conditions additionally on all later \(X\)'s. An analogous inequality holds for the other endpoint.

Take a random independent uniform index \(J_0\in[k]\), \(Z=Z_{J_0}\), and \(V=(J_0,U,Z_{<J_0})\). Its single-coordinate marginal law is \(q_k\). Moreover \(H(Z\mid V)=H(Z^k\mid U)/k\le s+o(1)\), by group capacity, and the previous estimates give the other two constraints in (7) with vanishing slack, since exact type entropy satisfies \(H(Z^k)=kH(q_k)+O(\log k)\).

The law of \(Z\) and the three conditional entropies can be preserved by a mixture of at most \(|\Omega|+3\) posterior laws on the edge alphabet (Carathéodory's theorem in dimension \((|\Omega|-1)+3\)). Approximating any \(q_0\) by types and passing to a compact subsequential limit of these bounded mixtures proves necessity for arbitrary \(q_0\). All finite-alphabet entropy functions here are continuous, including at the boundary.

### 5.2 Upper and uniformity

For a fixed local exact edge type \(q\) of length \(l\), choose an auxiliary law from (7). Round its joint contingency table to integer counts with prescribed exact column margins \(lq(z)\): round each column down and redistribute the leftover units in that column. The joint-law error is \(O(1/l)\) on a fixed alphabet, and all conditional entropy errors are \(O(\log l/l)\) by finite entropy continuity (use differences of joint and marginal entropies). Drop zero auxiliary rows, assign consecutive position blocks to the other row lengths, and take the cohort of all edge words having each resulting conditional type in its block.

Write \(C,A_0,B_0\) for the cohort size and its two endpoint-image counts. Multinomial counting gives, with errors uniform over all local types,
\[
 \log C=l H(Z\mid U)+O(\log l),\quad
 \log A_0=l H(X\mid U)+O(\log l),\quad
 \log B_0=l H(Y\mid U)+O(\log l).
\]
The endpoint images are **exactly** the products of the marginal type classes: for any endpoint word of the given marginal type in an auxiliary block, distribute each endpoint value's positions into its prescribed joint edge counts. No rectangular support within a cohort is assumed.

Permuting coordinates acts transitively on the full edge type class. Greedily choose a permutation of this cohort hitting the greatest number of still-uncovered edges, and record only the newly covered ones as a group. Average translate coverage fraction is \(C/|T_q|\); at most \(O((|T_q|/C)(1+\log |T_q|))\) groups suffice. Their total row-incidence exponent per local coordinate is
\[
                    H(q)-H(Z\mid U)+H(X\mid U)
                    =I(Z;U)+H(X\mid U),
\]
and similarly for columns. Each group size respects \(s\) with logarithmic local slack. This partitions the whole type (previously covered edges are not duplicated). There are polynomially many local empirical types, so summing their counts respects the prescribed rates.

No noncomputable choice of auxiliary distribution is needed to implement this finite construction. Enumerate the bounded-row contingency tables, and compare the integer multinomial cohort size and exact ratios \(|T_q|A_0/C,\ |T_q|B_0/C\) to generously rounded budgets. The rounding proof guarantees a suitable candidate. With arbitrary real infimal rates, choose computable rational approximations within the desired fixed slack. Greedy coverage can explicitly enumerate all \(l!\) coordinate permutations of all local word lists.

For the global tensor depth \(k\), take \(l=\lfloor\log(k+2)\rfloor\) (or another growing block length with \(\exp(O(l\log l))=\exp(o(k))\)). Precompute the local partition as above; its time and storage are \(\exp(o(k))\). Take Cartesian products of the actual local groups across complete blocks, with singleton groups on the remaining fewer than \(l\) coordinates. Both endpoint counts of a Cartesian product multiply exactly. Summing over global groups factors into the product of the local incidence sums. Group cardinalities multiply too; all slack sums to \(O(k\log l/l+l)=o(k)\). Mixed-radix counters enumerate each edge once with polynomial-in-\(k\) index operations per emitted word, and group boundaries are known. This proves the claimed uniformity, with allowed subexponential metadata even at the zero-space exponent. The ordinary physical tile algorithm then has uniformly generated index/control structure and exactly the required field data reads; this is not a fast arithmetic algorithm for unrestricted masked multiplication.

### 5.3 Consequences for matrix multiplication

Theorems 1 and 2 connect (7) to actual costs, not just abstract graph incidence:

- For unrestricted no-spill algorithms and \(s<b\), the exact raw-read exponent pair is specified by (7) after adding \(b\) to \(r_A,r_B\) (or taking larger budgets). The additive \(P\) in the finite graph bounds disappears because \(S_k/K_k\to0\) polynomially. The logarithmic graph-cover loss is subpolynomial. This holds for arbitrary formal rational tapes over every field and the bounded-error finite-state query algorithms of Theorem 2 at fixed finite field size and polynomial query/public-index exponents. The field rigidity conditions automatically hold for \(b>0\) and fixed mask powers.
- At every \(s\ge0\), the unrestricted no-spill region for the two augmented budgets \(Q_A+P,\ Q_B+P\) is the upward region specified by
\[
          u_A\ge\max(h_0,b+r_A),\qquad
          u_B\ge\max(h_0,b+r_B)
\]
for a pair satisfying (7). Lower follows by Theorems 1–2 and dividing incidence charges by \(K_k\); upper simply adds \(P\) to the tile read counts. In particular this evaluates the exact infimal exponent of **total** raw reads plus final emissions.
- In the literal-product repeated spill model, the exact infimal **total** movement exponent is the same:
\[
         \min_{\text{pairs satisfying (7)}}\max(h_0,b+r_A,b+r_B).
                                                                  \tag{8}
\]
Apply Theorem 1 and (7); the maximum of the two incidence-cost exponents is the exponent of their sum.

When \(b=0\) in exponent sense, the total exponent in (8) is simply the output exponent \(h_0\): even singleton edge groups read only \(2K_kP=P\exp(o(k))\). This does not require the finite-field rigidity hypothesis. For \(s\ge b\), do not interpret augmented budgets as a full pure-raw separate-bank region; resident input panels can produce many outputs without rereading one bank. The next section gives a stronger pure-bank result for rectangular dense masks.

### 5.4 An explicit case: disjoint complete rectangles

For illustration let \(\Omega\) be a disjoint union of nonempty complete rectangles, with disjoint row sets and disjoint column sets across components. Let rectangle \(j\) have sizes \(a_j\times b_j\), \(n_A=\sum_j a_j,\ n_B=\sum_j b_j,\ r=\sum_j a_jb_j\). Then (7) is exactly
\[
 \begin{split}
     r_A&\ge\max(\log n_A,\log r-s),\\
     r_B&\ge\max(\log n_B,\log r-s),\\
     r_A+r_B&\ge2\log r-s.
 \end{split}                                                     \tag{9}
\]
To see this, choose a probability law uniform independent within each rectangle, with branch masses \(t_j\). Write \(\alpha=\sum t_j\log a_j,\ \beta=\sum t_j\log b_j,\ H=H(t)+\alpha+\beta\). The branch label is determined by either endpoint. Private conditional entropies \(x=H(X\mid Y,U)\), \(y=H(Y\mid X,U)\) obey \(x\le\alpha,\ y\le\beta,\ x+y\le H(Z\mid U)\le s\). Conversely any nonnegative such pair can be attained by revealing the branch and independently revealing each endpoint with suitable public probabilities conditional on the branch; independence within the rectangle makes the two private entropies add exactly to residual joint entropy. Feasibility for this law is thus equivalent to the two inequalities \(r_A\ge H-\beta,\ r_B\ge H-\alpha\) and \(\max(0,H-r_A)+\max(0,H-r_B)\le s\). Maximizing over the branch masses gives (9), using finite entropy Gibbs maximization.

For any correlated law within components with the same branch masses, use the same reveal probabilities as for the uniform product law. Its conditional joint entropy is no larger. Its A-cost expression is \(H(t)+\sum_jt_j[H(X\mid j)+p_{Y,j}H(Y\mid X,j)]\), where \(p_{Y,j}\) is the probability of revealing Y in component \(j\); this is bounded by the corresponding uniform expression with \(\log a_j\) and \(\log b_j\). The B-cost bound is symmetric. Thus the product conditionals are worst and (9) is exact. This calculation does not replace (7) for masks with overlapping rectangles.


## 6. Dense rectangular pure-read example

For a complete mask \(G=X\times Y\), the two-bank pure-read frontier can also be evaluated above the small-memory regime. This illustrates why a single aggregate query bound does not describe the separately priced problem. Let
\[
 |X|=N^{a+o(1)},\quad K=N^{b+o(1)},\quad |Y|=N^{c+o(1)},\quad
 m=N^{s+o(1)},\qquad
 \frac{Q_A}{|X|K}=N^{x+o(1)},\quad \frac{Q_B}{K|Y|}=N^{y+o(1)} .
\]
Then the infimal pure-raw-read region for unrestricted no-spill formal computation, with \(x,y\ge0\), is
\[
 \begin{array}{ll}
 s<b: & x\ge c-s,\quad y\ge a-s,\quad x+y\ge a+c-s,\\[2pt]
 s\ge b: & x+y\ge a+c-s\quad\text{or}\quad
            x\ge b+c-s\quad\text{or}\quad
            y\ge a+b-s .
 \end{array}                                                       \tag{10}
\]
The same exponent result holds for the bounded-error finite-field query model under the polynomial public-index and query hypotheses of Theorem 2 (the \(b=0\) case is below). The boundary \(s=b\) is interpreted with exponent slack, not as a sharp constant on the register capacity. The high-space region can be genuinely nonconvex: sufficiently wide inner-resident panels favor one direction of raw rereads over the other.

Here are the additional arguments. Write \(I=|X|,J=|Y|,P=IJ\), \(u=Q_A/(IK)\), \(v=Q_B/(KJ)\). In the formal lower, (3) implies for an interval with \(e\ge4L\) outputs,
\[
                 (q_A+L)(q_B+L)\ge K^2e/8,
\]
because the retained rows and columns form a rectangle containing at least \(e-2L\) edges. Use \(e=\lceil C\max(L,L^2/K^2)\rceil\) with a large absolute constant. If \(e\le P/2\), split into full output intervals (\(n_0=\lfloor P/e\rfloor\) intervals). Cauchy's inequality gives \((Q_A+n_0L)(Q_B+n_0L)\ge n_0^2 K^2e/8\). The choice of \(e\) absorbs the pure \(n_0^2L^2\) term. At least one of the three other terms is of the remaining lower-bound order, giving
\[
        uv\gtrsim P/e,\qquad
        u\gtrsim JK/L,\qquad
        v\gtrsim IK/L                                      \tag{11}
\]
as alternatives. If \(e\) is of order \(L^2/K^2\), the product alternative implies one of the two individual alternatives. If \(e>P/2\), either \(L\gtrsim P\) (the product alternative follows from the raw compulsory floors) or \(L\gtrsim K\sqrt P\) (one individual alternative follows from the floors).

In the small-space case \(L\le K/4\), the additional \(2L\)-output grouping has some heavy row and some heavy column in every complete group by (3), giving separately \(u\gtrsim J/L,\ v\gtrsim I/L\); if there are too few outputs these follow from the floors. Combining with either individual alternative in (11) gives the product lower \(uv\gtrsim P/L\). This proves the claimed low-space necessary inequalities. At \(m\ge c_0K\) for any sufficiently small absolute \(c_0>0\), (11) yields the high-space alternatives. Constant memory slack yields (10).

For the quantum version with \(b>0\), take \(L=\ell_m,\ d_0=\lfloor K/4\rfloor\) from §4 and \(e=\lceil C\max(L,L^2/d_0^2)\rceil\). If \(e\le P/16\) use the capped input-query segments of §4.3. Some \(e\)-output assignment must admit both heavy sets, hence must satisfy (6). Inserting the query caps \(t_A,t_B\), with ceiling terms absorbed in \(O(L)\), gives
\[
            c_1 K^2 \le C_3\left(
            e Q_AQ_B/P^2 + L(Q_A+Q_B)/P+L^2/e
                            \right),
\]
using \(K/d_0\le8\). Choose \(C\) large enough to absorb the last term. The same three alternatives (11) follow. When \(e>P/16\), use the same dichotomy and floors as in the formal case. For \(s<b\), eventually \(L\ll d_0\); apply the additional individual-bank local bound in §4.2 with \(e_0=\lceil8L\rceil\le d_0\), cutting by \(\lfloor K/(2C_0)\rfloor\) queries to that bank alone. Comparably many outputs would require that many intervals, giving \(u\gtrsim J/L,v\gtrsim I/L\) separately. If the two-bank alternatives involve an individual bound, multiply it by the opposite individual bound in the low-space regime, as in the formal case, to obtain the product bound. Thus (10) holds at polynomial exponents.

For \(b=0\), the high-space condition in (10) is equivalent to \(x\ge c-s\) or \(y\ge a-s\): the product alternative adds nothing when both fail. If either exterior exponent is zero, the separate compulsory floors already suffice for this condition. Otherwise \(I,J\to\infty\). Specialize all but one inner lane to zero, leaving an outer product of independent uniform field vectors. With probability \(1-o(1)\), at least \(P/16\) actual outputs are nonzero. Use first \(e\) claimed nonzero entries in a segment's output record. On fixing the opposite vector, each claimed nonzero in a row supplies a one-variable affine constraint; if the opposite coordinate is zero this correctness event is impossible. The local entropy proof of §4.2 applies with one-dimensional row codes (length and distance one), no random rigidity required. Thus an \(e\)-output assignment avoiding the success bound has rectangle size at most \((C_0t_A+4L)(C_0t_B+4L)\). Take \(e=C L^2\) and segment caps proportional to \(eQ_A/P,eQ_B/P\) with a large absolute constant so fewer than \(P/(16e)\) segments occur. Whole correctness on a draw with enough nonzero outputs then requires a suitable large segment. Absorbing the \(L^2/e\) term gives \(Q_AQ_B\gtrsim P^2/e\) or \(Q_A\gtrsim P/L\) or \(Q_B\gtrsim P/L\); the first implies one of the individual alternatives. If \(e\) already exceeds a small constant times \(P\), the corresponding exponent condition follows from compulsory reads. Original raw queries to the fixed-zero lanes do not add active input frequencies, but are still charged. Dividing by \(IK,KJ\) and using \(K=N^{o(1)}\) gives the required exponent disjunction.

**Matching three tilings.** For the low-space feasible factors, choose row and column output-tile sizes comparable to \(\max(1,I/v)\) and \(\max(1,J/u)\), respectively. The individual and product inequalities ensure their area and row/column buffers are \(O(m+1)\); the tile upper realizes both budgets. In the high-space product alternative the same works when \(u\le J,v\le I\). Larger factors can instead use the respective one-bank construction: for \(m\gtrsim K\), retain as many entire A rows as fit in a constant number of \(m\)-word buffers and stream each B column once per row panel, producing its complete entries in that panel. This gives \(Q_A=IK,\ Q_B=O(KJ\max(1,IK/m))\). The transpose gives \(Q_B=KJ,\ Q_A=O(IK\max(1,JK/m))\). These cover the two individual alternatives at the level of exponents (constant slack at \(s=b\)). All three use ordinary exact multiplication with \(O(IKJ)\) arithmetic. No lower or upper here simultaneously optimizes fast arithmetic work.

For a square product \(a=b=c=1\), this includes the familiar aggregate query exponent \(3-s/2\) for \(0\le s\le2\). The contribution is not that known square bound, nor the natural separate-bank refinement of it by multiplying the heavy row and column counts. The complete rectangular rate region and its different capacity regimes, and the arbitrary mask versions of §§1–5, are the point.

## 7. Relation to primary work and limitations

- [Karl Abrahamson, *Time-space tradeoffs for algebraic problems on general sequential machines*, expanded UBC technical report TR-87-19 (1987), §7](https://www.cs.ubc.ca/sites/default/files/tr/1987/TR-87-19.pdf), and the [JCSS 1991 publication](https://doi.org/10.1016/0022-0000(91)90014-V), develop the classical rigidity and heavy/light row method for the square aggregate problem. The expanded primary report tracks the two query counts in its argument before bounding their sum; obtaining the square product-of-bank-counts refinement is natural from that method. [Yesha, JCSS 1984](https://doi.org/10.1016/0022-0000(84)90029-1) is an earlier general sequential time-space predecessor.
- [Beame, Kornerup and Whitmeyer, *Quantum Time-Space Tradeoffs for Matrix Problems*, SIAM Journal on Computing 2026](https://homes.cs.washington.edu/~beame/papers/quantum-matrix.pdf), Thm. 5.1, §5.1, and Prop. A.5, already establish the optimal square **aggregate** query bound and use separate recorded input sets and light/heavy rows and columns, including variable outputs. Their weighted-bucketing method is broader than our fixed-field additive Fourier argument with respect to arbitrary input subsets of a field. It can be adapted with additional clipped row and column accounting to derive rectangular exponent consequences; we do not claim that their method cannot yield our rates or that all our quantum proof ingredients are new. The affine low-list projection and row entropy deficit here supply a short group-free fixed-field proof of the required two-colored local success estimates. The new computational statements are the complete separately priced arbitrary-rectangle frontier and its arbitrary-mask graph characterization, not the previously known square tradeoff.
- [Ballard, Druinsky, Knight and Schwartz, *Hypergraph Partitioning for Sparse Matrix-Matrix Multiplication*, ACM TOPC 2016](https://arxiv.org/abs/1603.05627), §3.1, Thm. 4.10, and §5.6.2 already establish graph/hypergraph partition equivalence for standard sparse product DAGs with specified products and accumulation trees, including requested output masks. In their once-evaluated literal setting, the same edge-grouping objective here for a common inner width also follows directly by fixing one inner lane and averaging: their phase label sets constrain each of the A, B and C nets, hence partition the physical edges within each lane into bounded output groups; average over lanes to control the common grouping cost. This is prior, as are physical masked output tiles and sampled dense–dense multiplication graph partitioning; see [Bharadwaj, Buluç and Demmel, Distributed-Memory Sparse Kernels for Machine Learning](https://arxiv.org/abs/2203.07673), §§II.A–B, for the distinct distributed-memory SDDMM/SpMM context. The determinant routing step extends the lower to arbitrary linear re-synthesis with repeatedly evaluated literal products whose decoder contributions can be split and cancel. The differential and Fourier reductions use the same physical incidence objective but allow completely unrestricted computation subject to no spill.
- Gray–Wyner source coding and its type cover methods are classical. [Gray and Wyner, *Source coding for a simple network*](https://doi.org/10.1002/j.1538-7305.1974.tb02812.x) and [Yu, Anantharam and Chen, *Graphs of Joint Types, Noninteractive Simulation, and Stronger Hypercontractivity*, IEEE TIT](https://arxiv.org/abs/2102.00668) provide the information-theoretic context. In the usual common-description region with rates \(R_0,R_X,R_Y\), impose \(R_0\ge H(q_0)-s\), \(R_0+R_X\le r_A\), \(R_0+R_Y\le r_B\). This projection yields exactly (7): if an auxiliary has insufficient mutual information for that common-rate lower bound, reveal the whole edge with an independent calibrated flag to increase its mutual information to the bound (no higher than \(R_0\)) and decrease both private entropies. Type-class common-codebook coverage with conditional endpoint classes also appears explicitly in [Graczyk and Lapidoth, *Gray-Wyner and Slepian-Wolf Guessing* (ISIT 2020)](https://www.isiweb.ee.ethz.ch/papers/docu/rgra-alap-2020-3.pdf), §III-A; the type-cover method itself is therefore prior. The later preprint [Matveev and Romashchenko, *Beyond Mutual Information: Extension Profiles and Shape Functions of Random Variable Pairs*](https://arxiv.org/abs/2606.23849) studies the corresponding auxiliary entropy profiles on support graphs. No result from that preprint is a premise here. Thus we do not claim a new common-description entropy theorem. Its use to evaluate total incidence charges and the unrestricted no-spill graph reduction, with uniform physical compiler, is the contribution.
- [Ju, Zhang and Solomonik, bilinear rank expansion](https://doi.org/10.1137/20M1338599) and the related recursive communication literature study constrained computational graphs or bilinear encoders. Those bounds and ordinary sparse arithmetic algorithms address different objectives. We do not assert absolute priority beyond this bounded matched-primary review.

The theorems do not identify the optimum for arbitrary nonliteral *spill-enabled* arithmetic, for which the determinant endpoint argument no longer applies and the no-spill differential rank cap gains additional incoming intermediate words. They do not prove a new time-optimal multiplication circuit, tensor rank bound, improvement in the unrestricted MM exponent, or measured hardware performance. The uniform compiler optimizes the query exponent for fixed mask families; the finite arbitrary-mask result is a structural cost characterization rather than a polynomial-time optimal graph partition finder.

## 8. Reproducibility

The accompanying standard-library replay verifies formal full-spark derivative crop ranks on small shapes; exact finite Walsh affine-projector coefficients and their rank-one coset blocks; entropy-heavy-row checks and affine low-list examples, including rank-deficient column subsets; explicit small typed-mask cohorts, endpoint projections, greedy coverage and exact integer chain-entropy comparisons; literal tensor-product incidence multiplication; ordinary physical tile evaluations and their exact bank read ledgers; and determinant routing witnesses from cancelling/repeated contribution matrices. The replays are exact regression fixtures, not a substitute for the universal proofs or a hardware performance claim.

