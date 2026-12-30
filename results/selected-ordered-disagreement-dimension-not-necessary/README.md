# Optimal hard-SRM learning despite infinite selected disagreement dimension

**Candidate theorem, 2026-12-30.** Abstract realizable multiclass classification; no concrete model, training algorithm, hardware performance, or numerical optimization claim.

## 1. The open question and a stronger negative answer

Asilis, Dughmi, Sharan, Sun, Teng, and Wang, *Algorithmic Principles For Multiclass Learning Are Hard To Come By: Limits of Regularization and Proper Learning*, [arXiv:2608.26516v1](https://arxiv.org/html/2608.26516v1), 27 August 2026, Definition 5.9 and Proposition 5.10, define the selected ordered disagreement dimension of a fixed hard-SRM regularizer. They show finite dimension suffices and explicitly leave necessity open. Their Example 5.8 rules out the older (unselected) ordered disagreement dimension even after optimizing the regularizer, but its high-dimensional competitors never have to be selected.

We answer the selected-dimension question negatively in a stronger form.

**Theorem.** There is an explicit countable class H on a countable domain with countably many labels such that:

* H is closed in the product of discrete label spaces, and has finite range at every point.
* Its Daniely–Shalev-Shwartz (DS) and Natarajan dimensions are exactly one, the smallest nontrivial values. Its multiclass Littlestone dimension is exactly two. Each hypothesis uses at most three labels.
* One fixed, data-independent regularizer has the property that **every** induced hard-SRM selector realizes the optimal distribution-free realizable PAC sample complexity, up to universal constants: O(log(1/delta)/epsilon), for 0<delta<=1/4 and 0<epsilon<=1/4. The rule is proper and always interpolates realizable training data.
* **Every** regularizer on H, including every successful regularizer, has infinite selected ordered disagreement dimension. Thus changing the regularizer cannot repair the purported necessity.

The finite-alphabet analog gives H with DS dimension one and arbitrarily large finite label range K, where every regularizer has selected dimension Omega(log K) but the same constant sample complexity. The logarithmic separation is the maximal possible order for DS-one classes over K local labels.

For precision, a hard-SRM selector chooses a minimum of psi among the version space VS(S) of hypotheses agreeing with all labels of a realizable sample S. For a target h, Sel_psi(h) consists of all g that minimize psi on some h-realizable S. Its selected disagreement family is {Delta(g,h):g in Sel_psi(h)}, where Delta(g,h)={x:g(x)!=h(x)}. The dimension is the supremum of the binary VC dimensions of these families over h. Ties are included, as in the direct primary source. We require that a regularizer called successful actually attain minima on all realizable samples, avoiding vacuity.

## 2. A pair-interrogation extension of a private-label block

For each integer j>=1 take a disjoint main domain T_j=[2j]. Write F_j for all nonempty subsets A of T_j of cardinality at most j. Introduce a private label lambda_{j,A} for each A in F_j, distinct from all other private labels and from 0 and 1.

In addition to T_j, put into block j one new point m_{j,A,B}=m_{j,B,A} for every unordered pair of distinct A,B in F_j. The total domain X is the disjoint union of these finite blocks. Write h_0 for the everywhere-zero concept. For each A in F_j define h_{j,A} as follows.

* On the main domain T_j it outputs lambda_{j,A} on A and zero elsewhere.
* At a pair point m_{j,B,C} it outputs 1 if A is B or C, and lambda_{j,A} otherwise.
* Outside block j it outputs zero.

Let H contain h_0 and all these concepts. The pair points are ordinary fixed examples in the hypothesis class, not additional adaptive queries given to the PAC learner.

Two properties are central:

(I) At any point x, every nonzero label y fixes a fiber {h:h(x)=y} of size at most two. In particular every private label identifies one concept.

(II) At m_{j,A,B}, the fiber for label 1 is **exactly** {h_{j,A},h_{j,B}}. Other concepts in the same block emit their own private labels instead, not 0 or 1. Hypotheses outside the block emit 0.

Countability and finite pointwise range follow from the finite blocks. It takes only a finite number of hypotheses to agree with any prescribed nonzero label at any fixed point. Consequently a function in the product closure of H is either everywhere 0, and hence h_0, or takes a nonzero label somewhere, in which case every finite extension of this coordinate must agree with at least one of the at most two hypotheses in that fiber. The finite intersection property on this finite fiber gives a single hypothesis agreeing everywhere. Thus H is closed. Every hypothesis uses only labels 0, 1, and its own private label.

## 3. Uniform optimal PAC learning with a fixed regularizer

Set psi(h_0)=0 and psi(h)=1 for every other h. No sample dependence. This attains a minimum on every nonempty version space. If the sample contains no nonzero label, h_0 is the unique selected minimum. If the sample contains a nonzero label, (I) says that its version space lies in a fixed fiber of at most two hypotheses. Every hard-SRM selector remains consistent in either case.

Fix a target h* in H, an arbitrary probability distribution D on X and epsilon>0. Let e(g)=D(Delta(g,h*)). Given n>=2 independent labeled examples, partition the sample into fixed ordered halves S_1,S_2 of sizes floor(n/2),ceil(n/2).

If neither half contains a nonzero label, the learner returns h_0. If e(h_0)>epsilon, the probability of this event is (1-e(h_0))^n <= (1-epsilon)^n. Otherwise no large error arises from this case.

If the first half contains a nonzero label, fix the first such labeled point in this half. Conditional on the entire first half, its fiber F has size at most two. Any selected output on the full sample lies in F and must also agree with the second half. For each fixed g in F with e(g)>epsilon, the conditional probability of agreeing with all independent second-half examples is at most (1-epsilon)^{ceil(n/2)}. The union bound is over actual at most two candidates, before inspecting any second-half data. Hence the probability of any high-error consistent output in this case is at most 2(1-epsilon)^{ceil(n/2)}. Reverse the halves to handle the event a nonzero label occurred in the second half. These events need not be disjoint; their union covers every sample with a nonzero label. Summing yields the simultaneous guarantee for **all** possible tie-breaks, deterministic or randomized:

    Pr[there exists a psi-minimizer g on S with e(g)>epsilon]
      <= (1-epsilon)^n + 4(1-epsilon)^{floor(n/2)}
      <= 5 exp(-epsilon floor(n/2)).

This establishes the asserted universal sample bound, and requires neither a special tie-break nor a hypothesis-dependent prior. There is also a matching minimax lower bound: choose h_0 and any h_{j,A}, a main point x in A on which they differ, and a point z in another block where both agree. For 0<epsilon<=1/4 put mass 2epsilon on x and the remaining mass on z. When no x has appeared, the sample has the same law under both targets. Under equal prior on the two targets any learner, even improper and randomized, has probability at least (1-2epsilon)^n/2 of error greater than epsilon for one of them on average over targets. Thus the dependence on epsilon and delta is optimal up to constants (for delta<=1/4).

## 4. Infinite selected dimension for every preference rule

Now take an arbitrary regularizer rho, not necessarily the successful one above. In block j, choose A* maximizing rho(h_{j,A}) over the **entire finite** F_j. T_j\A* has size at least j, so fix a j-element set W in that complement.

For each nonempty U subset of W, U belongs to F_j and U differs from A*. Use the one-example h_{j,A*}-realizable sample with instance m_{j,A*,U} and label 1. By (II), its version space is precisely {h_{j,A*},h_{j,U}}. Maximality gives rho(h_{j,U})<=rho(h_{j,A*}), so h_{j,U} is an **actual selected minimizer**, not a hypothetical competitor that never wins. On W the target is identically 0 and h_{j,U} differs at exactly U, hence Delta(h_{j,U},h_{j,A*}) intersect W equals U.

The empty subset is realized by h_{j,A*} itself, which is an actual minimizer on a one-example sample from any point in A* carrying its own private label. Thus every subset of W is a trace of a selected disagreement. This gives selected dimension at least j for rho. Since each positive integer j is available, the dimension is infinite for **every** rho. The proof uses only finite two-element minima and singletons, so it applies without any global attainment assumptions.

Private labels at nonincident pair points are important. Giving all nonincident concepts the common binary label 0 would still prove the claimed SOD separation and good learning, but would create two-dimensional DS pseudo-cubes from intersecting incidence pairs. The stated construction prevents those cubes.

## 5. Minimal DS dimension and sharp finite-alphabet order

A multiclass DS pseudo-cube on a finite set of coordinates is a nonempty finite set of vectors such that each vector has, for every coordinate, another vector differing in that coordinate alone. Projection onto any subset of these coordinates preserves this property, so it suffices to rule out two-coordinate pseudo-cubes.

Consider two different domain points. If either is a main point, each nonzero label there comes from a unique hypothesis. In a projected pseudo-cube a row with that label could not vary the other coordinate, so all rows would have to be 0 in the main coordinate. They could not then vary it. If both are pair points in different blocks, a row nonzero on the first necessarily has zero on the second, and every row having its same nonzero first-coordinate label must also be zero on the second. Again no such row can occur. If both pair points are in the same block, rows zero in either coordinate are exactly the all-zero row (all outside hypotheses have the same pair projection); that row cannot vary just one coordinate. Among the remaining rows, every private label comes from a unique hypothesis, so any pseudo-cube would have to use only label 1 in the first coordinate, which cannot vary. These cases exhaust all choices of two points. A one-coordinate pseudo-cube exists since H contains two concepts differing at a main point. Thus DS(H)=1, and Nat(H)=1 since the Natarajan dimension is sandwiched between one and DS(H).

For Littlestone dimension, at every root instance x any two different labels include a nonzero label, whose fiber has size at most two. That child cannot realize a complete binary tree of depth two, which requires at least four concepts. No tree of depth three is shattered. Conversely take a pair-marker root in one block. The label-1 branch contains two distinct concepts, differing somewhere in that block. The label-0 branch contains h_0 and a nonzero concept of another block, also differing somewhere. Choosing the appropriate one-coordinate child test in each branch realizes a complete depth-two binary tree. Hence Ldim(H)=2.

For a finite-label statement, retain h_0 and any two blocks, one of size parameter j and one of size parameter 1 (if j=1, use two disjoint copies). Their maximum local range is K_j=|F_j|, or two when j=1: at a pair point it consists of 0,1 and |F_j|-2 private labels. Main point range is at most this number. Different blocks may use the same private label names since they never meet at a point; therefore local and global alphabet sizes can be made the same up to an additive constant by relabeling block-private labels consistently. The selection, PAC and dimension proofs remain unchanged. As |F_j|<2^{2j}, for any K>=16 one can choose j=floor(log_2 K /2) with local range at most K and global range at most K (in one block only |F_j|+2 labels, and for this choice |F_j|+2<=2^{2j}<=K; reuse the private names for the size-one block so there is no further increase). Its selected dimension is at least j for every rho.

To see that logarithmic order is maximal, let any class of Natarajan dimension one have at most K labels at each point. On m coordinates its set of restrictions has size at most 1+m binom(K,2). Here is a direct proof. Delete the last coordinate. For every shorter restriction s, the number of excess extensions over one is bounded by the number of unordered pairs of available last-coordinate labels. A fixed pair of labels can occur above at most one s, since two distinct such s differ in some earlier coordinate, and the four corresponding extensions Natarajan-shatter those two coordinates. Induction on m gives the claimed count. Shattering m points by any disagreement family relative to any target requires at least 2^m distinct restrictions, even with no minimizer exclusions. Consequently m<4 log_2(2K): for m>=4 log_2(2K), 2^{m/2}>=4K^2 and 2^{m/2}>=m, contradicting 2^m<=1+m binom(K,2). This upper applies to SOD and the older OD dimension. Hence our all-regularizer impossibility is of sharp logarithmic order even at finite alphabets and fixed DS one, and extends without bound while statistical sample complexity stays constant.

## 6. Prior-art boundary and reproducibility

* Direct equal-scope comparator: Asilis et al., [2608.26516v1](https://arxiv.org/html/2608.26516v1), Section 5.2, Definition 5.9 and paragraph before Proposition 5.10. Their older OD counterexample (Example 5.8) supplies the private-label subset-block archetype but does not force any of those competitors to be actual selected minima. The pair-fiber extension and preservation of DS one and the constant optimal rate are the new mechanism here.
* Hou, [2607.23449](https://arxiv.org/abs/2607.23449), fixed *local* regularization impossibility, and Jafar et al. (2025) cited by the direct comparator, concern different regularizer models. We do not claim a new failure of local or weighted regularization, nor a characterization of all properly learnable classes.
* Brukhim et al., [2203.01550](https://arxiv.org/abs/2203.01550), establishes the qualitative DS characterization. Pabbaraju, [2604.24749v5](https://arxiv.org/abs/2604.24749v5), establishes sharp multiclass/list sample complexity. The PAC guarantee here is for every minimizer of a specific fixed proper rule, independently of those results, and the lower is a direct elementary two-target test. Search through 30 December 2026 of arXiv, direct author records and the exact phrase "selected ordered disagreement dimension" found the named question still listed as open and no equal-scope primary resolution.
* The theorem is information-theoretic and concerns only abstract finite/countable concept classes with IID labeled examples. It makes no claim of an efficient optimizer for arbitrary classes, no model behavior prediction, and no experimental GPU/LLM gain.

The accompanying Python fixture builds literal main and pair-point label tables, checks actual single-example version spaces and all selected shattering patterns for each possible maximizing target, peels two-coordinate pseudo-cubes on finite blocks, checks physical depth-two and absence of depth-three Littlestone witness conditions, and evaluates exact IID multinomial support probabilities and high-error-minimizer mass on rational finite distributions. It uses no floating point or external packages. The proof is general, while these finite checks are reproducible controls.

Run from this directory:

    shasum -a 256 -c SHA256SUMS
    bash replay.sh
