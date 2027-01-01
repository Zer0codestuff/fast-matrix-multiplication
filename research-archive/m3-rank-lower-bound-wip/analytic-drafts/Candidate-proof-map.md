# Candidate ordinary-rank lower bound: corrected proof dispatch

**Mathematical work in progress, 1 January 2027.** This is an outline of the internally cross-checked mathematical candidate, not an externally reviewed proof or a complete Lean theorem. The local arguments retain their exact hypotheses. The active proof does not use a conjectural stronger ordinary span-four bound or moving-coordinate shortcuts.

## Statement and reduction

Let K be any field and I a finite index set. Suppose arbitrary K-linear forms a_i,b_i on Mat_3(K), and arbitrary matrices W_i, satisfy

    AB = sum_{i in I} a_i(A) b_i(B) W_i

for every pair A,B. The proposed conclusion is |I| >= 22. No bound on border rank, arithmetic circuits in general, or the matrix multiplication exponent is asserted.

By the credited Ivanov theorem, a counterexample has exactly 21 terms and is minimal. Extending scalars preserves the equality. Among length-21 exact tapes over extensions of the original field, maximize the total number of actual rank-one native tests supported on precisely three literal terms. This maximum is attained because the integer is bounded. Passing to the algebraic closure of a maximizing field does not increase the maximum. All subsequent exchange/rebase arguments must preserve exactness; maximality is used only in this extension-maximal setting. The final statement should not impose minimality, nonzero terms, decidable equality on the index, or algebraic closure on its public caller.

An actual atom is a nonzero rank-one native test whose literal coefficient support has size three. In the exact setting, same-orientation atoms have disjoint supports. A native rank-one slice has mass at least three, and sizes four and six are excluded by the checked native capacity chain.

## Foundations and local forcing

Use the native restricted slice ranks f_3 >= 9, f_4 >= 11 (strict >= 12 unless both aggregate widths are two), f_5 >= 14, f_6 >= 15, f_7 >= 17, and f_8 >= 19. Here these are bounds for an exact full-held native restriction, not bounds on an arbitrary projected tensor. Graph deletion is legitimate only when the projection fixes the entire native held bank; completion by residual terms is used explicitly when transferring a restricted identity to a native bound.

Literal banks of dimensions 1,2,3,4,5 have capacities 2,4,5,7,9, respectively. If the literal bank contains the entire native pointbank of dimension three, dimensions 4,5,6 have the sharper capacities 5,8,10. Physical point and plane capacities are 3 and 8. The thin-seven capacity is 13. The ordinary span-four cap is deliberately only 7 in this proof. The generic projective mask square has dimension six (the no-conic theorem); none of these bounds assumes the proposed rank-22 conclusion.

For a generic source, the first and second conductor spaces describe diagonal mask products within the physical coefficient codes. The alternating quotient and native zero-free multiplication give the relevant small dimension profiles. The candidate excludes second-conductor dimension at least two by exact product and native rank arguments; when one has at most one actual station in the chosen orientation, the only surviving dimension profiles are (t,d,e)=(0,3,5) and (1,2,4).

The (0,3,5) branch has separate zero-station, disjoint-station-complement, and coupled-station-complement arguments. The moving invertible branch uses the elementary polynomial/adjugate obstruction, not specialization of a semisimple or inseparable normal form. The other moving branches separate rank-four and rank-five spaces, common-image and common-kernel cases, and fixed versus varying literal directions.

For (1,2,4), split rank-one, singular, and regular second responses. In the regular branch, the two distinct or repeated eigenvalue gauges are treated separately. Zero-station is separate. A moving one-station omitted set cannot have size at least six. Fixed omitted sets of sizes seven/eight use native row/plane capacities; size six uses a selected two-word response (not an assumption that the entire partial conductor has dimension two). The fixed sizes four/five require the entire partial-conductor classification first. For fixed I5 the exact low chart has two independent extra quotient rows or one, q=l in {5,6}. The delicate independent-extra q=l=5 branch splits f(theta)=0 and nonzero and then literal half-bank dimension four/five. Rank-one normal guards and the moving-gauge repairs are essential; the older gauge-dependent comparison of a normalized coordinate row at different generic sources is not used. See the accompanying rank-one-normal argument.

The local forcing objective is at least two actual atoms in each orientation of the extension-maximal tape. This is a mathematical candidate dispatch. The global formal forcing wrapper still has explicit unresolved geometry premises; a conditional Lean interface is not an unconditional theorem.

## Finite physical station graphs

Once each orientation has at least two atoms, it has at most five. For example, any three same-orientation atom axes are independent because otherwise their three disjoint triples lie in a physical plane of maximum mass eight. An opposite atom can hit at most three triples and miss at most two independent axes. This bounds the counts by five.

Station intersections are literal label intersections. Opposite-mode stations meet in at most one literal term, characterized by the nonzero reciprocal scalar. A triangle of intersections must use one common literal label, by the rank-one held factor identities. Cyclic rotation, reversal, and relabeling sort these finite counts. The finite physical numbering/transport has 20 sorted count profiles and the exact residual family below.

| Sorted counts | Remaining canonical keys after graph reduction |
|---|---|
| 222 | (1,1,1); (5,3,1); (6,5,3); (9,6,6); (11,6,6); (15,6,6); (7,6,6); (11,7,6); (6,6,6); (7,7,6); (14,11,1); (7,10,3); (10,11,3); (11,11,3); (15,11,1); (14,11,7); (15,10,3) |
| 223 | (6,29,27); (6,30,27); (14,14,22); (14,30,22); (7,30,27); (8,47,31); (10,39,15); (12,55,23) |
| 233 | (29,238,27) |
| 333 | (95,473,500); (238,238,238) |

The internally cross-checked mathematical candidate has written arguments for all 28 of these local cases. In particular the 730 branch retains the simultaneous 11/12 selector guard in the overlapping chart, and an arbitrary nonzero dummy parameter in the other chart before its legitimate gauge conversion. The old assumption that the parameter could always be erased is not used. The weighted 233 proof retains its free scalar. The odd matching uses exact extension-maximality and the canonical-link argument; its generic projections do not assume arbitrary native rank transfer. The fixed-I5 moving skew normal must be proved fixed when fixedness is used, or avoided by literal component decomposition and current-gauge physical contractions.

## Current formalization status

The earlier canonical no-conic, weighted 233 and three high 222 exclusions remain checked. The entire low 223 physical dispatcher now has a checked local terminal. New dated source snapshots include additional checked low 222 leaves, the native odd matching prefix, exact graph/reflection certificates, the fixed I4 regular local wrapper and both fixed I5 q5 independent-extra f(theta)=0 local terminals. The remaining odd matching terminal, other low 222/333 physical terminals and the nonzero-f fixed-I5 and other forcing geometry still need complete formal dispatch, together with a fresh coherent source rebuild and the final unconditional arbitrary-field public theorem. The dated snapshot documents exact module status instead of treating written mathematics as Lean certification.
