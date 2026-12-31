# Two moves for Alice suffice for majority three-coloring every forest

**Theorem.** In the majority coloring game on an arbitrary finite forest with a palette of three colors, Alice wins if she is allowed two individual moves for every one move by Bob. The guarantee is valid whether Alice plays one or two moves before the first Bob move (and also if Bob starts). Every uncolored vertex has a legal color throughout this strategy. The statement extends to any larger constant allowance of Alice moves per Bob move.

This resolves the full finite-bias existence question in [Chawda, Nanoti, Sankarnarayanan and Srinivasan, arXiv:2609.37796v1, Sec. 7, Question 4](https://arxiv.org/html/2609.37796v1#S7), which asks whether there is some constant m such that m Alice moves per Bob move suffice for every tree on three colors. The paper establishes the ordinary one-for-one game upper bound on specific classes (subdivisions, 2-caterpillars and rooted trees with leaves at fixed depth at most four), and describes several failed natural strategies on arbitrary trees. A separate [arXiv:2609.23803, FSTTCS 2026](https://arxiv.org/abs/2609.23803) proves the ordinary one-for-one upper bound for forests of maximum degree at most four. The present theorem is unconditional with no degree or depth bound, in the biased game only. **It does not settle the ordinary one-for-one conjecture**; in particular, we do not claim that the bias two is necessary. Current arXiv, web and GitHub-title searches through Dec. 31, 2026 found no equal-scope answer to Question 4. The new mechanism is a two-move invariant restoration with at most one upward overflowing count and a proof that this overflow cannot propagate further. This is a combinatorial strategy existence result, not a graph-solving or hardware-performance claim.

## 1. Rooting and the invariant

The majority game colors one previously uncolored vertex in each individual move, and all colored vertices must at all times have no more than half of their neighbors colored their own color. For vertex v let b(v)=floor(deg(v)/2). A colored vertex is saturated when the number of its same-color colored neighbors equals b(v); an uncolored neighbor may not take its color.

Root each nonempty component at its **first colored vertex**, whoever colors it. This is possible on a tree without changing any prior parent relation, since the component was entirely uncolored immediately before its first move. Thereafter the root is colored and parent/child relations are fixed. A singleton component is simply finished when first colored.

For an uncolored vertex v in a started component, let n_v(c) denote the number of its already colored children of color c. The stable invariant is:

* no uncolored vertex has a saturated colored child;
* n_v(c)≤b(v) for every uncolored v and every color c.

For any uncolored v in a stable state, a legal color exists. If its parent is colored, use a color different from the parent: no child is saturated, and the same-color count of v is just n_v(c)≤b(v). If its parent is uncolored, any color works. In a not-yet-started component any first color is legal.

A harmless individual Alice move from a stable state is to color any uncolored vertex with a colored parent in a started component, using a color different from its parent. Such a vertex exists whenever that component is not finished: along a root-to-uncolored-vertex path choose the first uncolored vertex. The move is legal, and changes no child count of any still-uncolored vertex. It cannot saturate its colored parent (different colors). If a colored child becomes saturated, that child's parent is now colored, so there is no newly saturated child of an uncolored vertex. The newly colored vertex itself has a colored parent, so its possible saturation is harmless too. Hence the stable invariant persists. If all started components are finished, Alice can instead start a new one by coloring any vertex as root; its empty child counts and possibly saturated root preserve the same invariant. Thus spare Alice moves can always be spent harmlessly until the game ends.

## 2. One Bob move creates at most one urgent vertex

Assume a legal stable position before Bob's move, and let him color x legally. If he starts an untouched component, choose x as its root; the position remains stable. Otherwise consider its fixed parent y, which exists because x is not the already-colored root.

If y is uncolored, the only uncolored vertex whose child counts can change is y. Only its count for color(x) increases. If x itself is saturated, it is the only possible newly saturated child of an uncolored vertex, namely y. Colors of previously colored neighbors of x do not change; newly saturated colored children of x now have a colored parent, and y is uncolored.

If y is colored, no uncolored vertex's child count changes. If y newly saturates on this move, its previously uncolored parent, should it have one, may acquire one saturated child. The newly colored x and all its colored children have colored parents, so they create no other such violation. No other colored vertex can newly saturate, because same-color counts change only at x and its neighbors.

Thus either the stable invariant still holds or there is exactly one urgent uncolored vertex P. It has at most one saturated colored child, and at most one overflowing child color (count > b(P)); any overflow is by one. **If both defects occur, the saturated child's color is exactly the overflowing color:** both were just created by the same Bob move on a child of P, as the preceding argument shows. In particular at most one color, call it a if it exists, is exceptional due to P's children. Choosing a color different from a and different from P's parent color (if its parent is colored) is always legal; the parent's potential saturation is also avoided, and the remaining children are below or at the cap and nonsaturated. Every other uncolored vertex is in the stable situation. This proves legality at all vertices even immediately after Bob.

## 3. First corrective move: possible single upward overflow

Alice will first color P. If P has a colored parent, choose a color different both from the parent's color and from its exceptional child color a (if any). There are three colors and at most two exclusions. This is legal by Sec. 2. The parent cannot newly saturate; newly saturated children have a colored parent; P itself has no uncolored parent. All defects vanish in this single move.

Now suppose P's parent Q is uncolored. Since the root is colored, Q is not a root, and Q has its own parent. Moreover P, which has a child defect, has at least one child and the parent Q, so b(P)≥1. The number of colored children of P is at most deg(P)-1≤2b(P).

We claim that P has a color c with n_P(c)<b(P) that is not the color of its saturated child (if any). If at most one child count is at least b(P), at least two colors have count strictly below b(P), so excluding one saturated-child color leaves one. If exactly two child counts are at least b(P), the bound of 2b(P) on their total forces them to equal b(P), with all other counts zero. Since b(P)≥1, the zero-count color is strictly below b(P); the color of a saturated colored child must have positive count, so this zero-count color is not excluded. Three counts at least b(P) are impossible. This proves the claim, including when there was overflow.

Every such c is legal (all colored children except possibly the single saturated child are nonsaturated, and Q is uncolored), and choosing it leaves P strictly nonsaturated. Hence it gives Q no saturated child. Q was not urgent before this move and its child counts were all at most b(Q); choosing c can overflow at most its count for c, by one.

If some such c has n_Q(c)<b(Q), use it and the stable invariant is restored. Otherwise use any such c. The only remaining violation is now the overflow at Q, by one in color c. There is **no** saturated child of Q. All other uncolored vertices have both invariant properties, as only the colored status of P has changed and P has not saturated. At Q the overflowing color is an additional single excluded color; with at most one color from its own colored parent, at least one legal color remains. Thus even if this intermediate position occurs, every uncolored vertex still admits a legal color.

## 4. Second corrective move: the overflow cannot propagate

If the first corrective move created the sole overflow at Q, use Alice's second move immediately on Q. Write c for its overflowing child color. There is no saturated child of Q.

If Q's parent is colored, choose any color different from that parent's color and from c. The same-color count of Q in this color is at most b(Q), no saturated neighbor is given its own color, and its parent cannot newly saturate. No uncolored vertex acquires a newly saturated child or an overflowing count. This restores the stable invariant.

If Q's parent R is uncolored, total colored child count of Q is at most deg(Q)-1≤2b(Q). Since n_Q(c)>b(Q), both other colors have counts strictly below b(Q). (Here b(Q)≥1 because Q has a parent and child P.) Also R is a nonroot uncolored vertex, has an uncolored child Q prior to this move, and has at most deg(R)-2 children other than Q. As R is stable,

    n_R(1)+n_R(2)+n_R(3) ≤ deg(R)-2 ≤ 2b(R)-1.

In particular b(R)≥1 and at most one color has count b(R). At least one of the two colors strictly below b(Q) for Q is strictly below b(R) for R. Use it at Q. It is legal: Q's parent is uncolored and no child saturated. Q itself is strictly nonsaturated and raises no count above the cap at R. All other invariant properties are preserved.

This restores the stable invariant with the second Alice move in all cases. If fewer than two corrective moves were needed, spend the spare moves harmlessly as in Sec. 1. At all states, including after Bob and after the first correction, the given arguments ensure a legal color at every uncolored vertex. Finite termination follows because each move colors one previously uncolored vertex. The root initialization permits either player to make the very first move and works independently across components. This proves the theorem.

## 5. Reproduction

The accompanying standard-library Python controls exhaust integer local child-count tables through degree 28, all possible single new saturated-child colors and literal overflow combinations, legal color exclusions, strict non-saturation, the parent cap census, and the two-step recovery ledger. The finite controls check the exact arithmetic lemmas of the proof rather than implementing a graph or game solver. The proof above establishes the universal theorem.
