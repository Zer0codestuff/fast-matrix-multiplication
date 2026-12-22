# F661 · Elementary minimum refactors preserve affine-line components of C-pivot readbacks

**Theorem.** Fix a tensor S over a field K, distinguished nonzero C vector e0, and exact lists of minimal length R_K(S). A *pivot readback* is the contraction W=ℓ·S with ℓ(e0)=1 and ℓ annihilating a basis of displayed C-factor rays modulo e0 (assume the C support is full so those bases exist). Let V be the set of matrices arising by pivot readbacks of any minimum list for S. Equip V with the graph joining points on any entire affine K-line contained in V. The set of components of this graph represented by the pivot readbacks of an actual list is invariant under elementary flips. In fact it is invariant under arbitrary exact 2→2 replacements at minimal length.

**Corollary.** For |K|>2, if affine master coordinates of W take values only in {0,1} at all allowed readbacks, their joint value sets on actual minimum lists are invariant under these moves. Canonical unique-mask-pivot lists with different Boolean masters therefore cannot be joined, even over F₃. This sharpens the q=2 / F₃ boundary of D704 for intrinsic Boolean gates; it does not extend to arbitrary 3→3 packets, nonminimum lists, or encodings with neutral readback. More generally any affine observable with image restricted to a proper subset of K is constant along each such full line; a vector image in a set containing no full affine line is likewise constant.

## 1. Whole algebraic lines factor through one elementary switch

A common-C flip leaves the full list of C-factor rays unchanged; so the same ℓ witnesses precisely the same W in both lists. A common-A or common-B elementary flip can be written as a shear with parameter t, leaving one C factor C1 unchanged and replacing C2 by C2−t C1. The input is t=0, desired output t=1 after the usual rescaling of representatives. For **every** finite t the shear identity holds. Such an intermediate is a genuine minimum-length list, because a zero/proportional pair or duplicate can be removed or merged and would contradict minimality of S. (If the list is literally unchanged for a particular t, it is still an allowed list for defining V.) All remaining factors stay fixed.

Fix an old normalized pivot ℓ0. If its pivot basis does not use C2, keep it. If it uses both C1 and C2, their projected span and simultaneous zero condition are unchanged, so again keep it. Otherwise write its pivot basis as P=(P1,…,Pτ−1) plus C2, and consider the affine line of covectors
```
L = { ℓ : ℓ(e0)=1, ℓ(P_j)=0 for all j }.
```
It is indeed a line since those τ−1 star projections are independent.

* If ℓ0(C1)=0, old ℓ0 kills the new C2−C1. If its projection fails to extend P, then C1's projection **does** extend P (since their sum gives the old C2), so take C1 in its place. The readback is literally unchanged.
* If ℓ0(C1)≠0 and a point ℓ∈L has ℓ(C1)≠0, set t=ℓ(C2)/ℓ(C1). The projected C2−tC1 must extend P: otherwise it is P-combination plus c e0, and ℓ kills it, so c=0. Then evaluating the old ℓ0 gives `0=−tℓ0(C1)`, forcing t=0, contradicting independence of the old C2 pivot. Hence ℓ is a valid pivot on this finite-t intermediate.
* If ℓ0(C1)≠0 but ℓ∈L has ℓ(C1)=0, linearity shows the star projection of C1 is not in the span of the P_j (otherwise its value on L is constant). So this ℓ is realized already on the **old** list by pivoting C1 in place of C2. This is the would-be pole of the finite shear parameter, and is the crucial extra point over F₃.

Therefore in the nontrivial case **every** point of L is realized by a minimum readback, not merely all but a field scalar. Its linear contraction W(L) is an entire affine line in V or a single point. At t=1 there is a realized point of L: if C2−C1 extends P choose its pivot; if not, choose C1, whose star projection must then extend P. Thus the original W shares an affine-line component with some output W'. Apply the same argument to the inverse flip, proving equality of component sets. No assumption of identical pivot choices across all intermediates or of unique readback was needed.

## 2. Arbitrary 2→2 at the minimum

The sum of two selected atoms has rank two: rank one or zero would directly save a displayed term from S. If their factor rays are independent in all three legs, Kauers–Moosbauer Lemma 5 says the equality cannot change the two atoms. In any nontrivial case the two old atoms therefore share exactly one factor ray (sharing two makes their sum rank≤1). On that common factor the two-term sum is a rank-two matrix in the two remaining legs. Kauers–Moosbauer Theorem 7 / the basic rank-two flattening forces the two new terms to share the same ray and have the same two factor spans. Two bases of a rank-two matrix factorization are related by a GL₂ change and its inverse transpose. Gaussian elimination factors the change into elementary shears, scalar rescalings within an atom's representatives, and reordering. The latter two do not change the unordered actual atom pair. Each intermediate shear is valid at count R_K(S) by minimality, as above. Thus any actual exact two-term refactor is represented by elementary steps *at the minimum*, and obeys the same invariant.

## 3. Application and boundary

An identity-anchor chart reads the Y or X entries as affine (indeed coordinate) functions of W. If a master bit is intrinsically Boolean on every completion, its values over W(L) can only be {0,1}; a nonconstant affine function on a whole K-line is surjective onto K, impossible for |K|>2. Apply this to all masters coordinatewise. In D701's canonical charts the star masks already supply the sole pivot basis (actives have C=e0). Two such minimum lists with different masters are therefore genuinely disconnected under any 2→2 refactors whenever |K|>2, including F₃. D701 uses larger packets and does not contradict this. D699 over F₂ has no obstruction because {0,1}=F₂. D731 and finite-field F657 deliberately keep a reserve slack and do not satisfy the minimum premise.

## 4. F₃ arity boundary is sharp for this Bool observable

D704's wx=1 exception is realized by an exact tensor, but needs three terms: let
`S=(a⊗b+a'⊗b')⊗e0+a'⊗b⊗e_X+a⊗b'⊗e_Y`, with the displayed mode bases independent. For x=1 or 2 in F₃ take the three atoms
`(a+x a')⊗(b+x b')⊗e0`,
`a'⊗b⊗(e_X−x e0)`,
`a⊗b'⊗(e_Y−x e0)`.
The C slices are independent, so each list is minimum of rank 3. The two lists have respective master bit x−1 equal to 0 and 1; subtracting cancels all cross terms and the two lists represent the same S since x²=1. The pivot chart wx=1 admits exactly these two master values. They are connected by one arbitrary 3→3 refactor, but cannot be joined by any 2→2 path by the theorem. Directly, the three factor rays in each leg of each individual list are pairwise independent, so those two vertices are isolated under elementary flips. This separates the q=2 improvement from an incorrect extension to q=3.

Primary reference for the two-term classification: [Kauers–Moosbauer, §§2–3, Lemma 5 and Theorem 7](https://arxiv.org/html/2212.01175). Earlier local obstruction D704 obtains a rank-one interpolation with a possible missing scalar. Here it is the explicit C-pivot line *and its alternate old pivot at the pole* that removes this loss for elementary/minimum 2→2. No publication.
