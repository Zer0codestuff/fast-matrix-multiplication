# D23 — Independent audit: all DPS201 four-release fibers have binary rank 21

The claim quantifies over each of the 35,960 choices of four among the
32 original DPS201 anchored products. The other 28 stay literally fixed.
The residual binary tensor in each fiber has rank 21, not rank 20.
This does not establish a lower bound for unanchored M4.

## Coverage in the ambient trace tensor

Verify the original eight-cube residual, embedded in its three native
marginals, against all 4,096 coordinates of M4 minus the 32 anchors.
Modulo those marginals the anchor factors in each mode form eight independent
labels, each used four times, and no two anchors share a pair of labels.
Independent monotone peeling eliminates every selection of 1, 2 or 3
anchors and 35,600 of size four. Each peeled term supplies two private
mode directions. A form in one mode separates it from the remaining
tensor; killing any active candidate factor under that form preserves
all remaining native terms in that mode, while a projection in the other
private mode kills the released term. The residual rank drops by at
least one per peel.

Among the 360 fully unpeeled sets, 72 have shape (2,2,4): the fourth-label
axis has four independent quotient labels, and the flattened opposite
pair directions are independent because they project onto four distinct
coordinate pairs. A retraction on the four-dimensional outside mode
kills four candidate terms with independent quotient vectors; the other
two modes can kill one corner each of their 2×2 rectangle per each
distinct endpoint (use the four-edge cycle matching). Thus all four
released terms disappear as well. This reduces to the original residual.

The remaining 288 sets have shape (2,3,3). Independently verified all
1,152 raw ambient transports: each cycle of invertible binary 4×4
basis maps acts by the corresponding left/right inverse product,
and odd mode permutations also transpose every factor. All native bases,
all 32 literal anchor vectors and all 512 residual coefficients
transform as claimed. The 288 choices form exactly the supplied single
orbit with representative (0,1,20,28).

## One uniform matroid proof, independently counted

For the representative, take outside dimensions (3,3,2) and the four
old directions (1,1,1), (2,2,2), (4,2,1), (1,4,2) in one exact basis.
The union matroid of the three quotient-vector matroids is on labelled
old and candidate products. The old four are independent in this union
(three in A, fourth in B). If the union's rank is eight they extend to
an independent set of eight, hence include four candidate products.
The independent quotient directions assigned to each mode prescribe
three linear maps from the outside factors to the native factors; extending
these maps defines retractions fixing the native cube and annihilating the
assigned products. They kill all four old plus at least four candidates.
A putative rank at most 20 then induces rank at most 16 for the original
eight-cube, contradicting F30/D21.

If instead the union has rank at most seven, Edmonds' union rank formula
gives a set of indices X with |E\X| + a + b + c ≤ 7, where a,b,c
are the ranks of X in the three quotient-vector matroids. Enlarge X to
all terms whose quotient directions lie in the same subspaces U,V,W;
this cannot worsen the inequality. Let e count the four old directions
outside the product of those subspaces. The candidate then has at most
7−a−b−c−e outside directions. In the tensor quotient by
U⊗V⊗F2², the native part and all inside candidate terms vanish, so
the projected known outer tensor requires no more than that many
rank-one images. This quotient only forgets some conditions on C and
is therefore safe as a necessary, possibly weaker check.

The independent checker constructs each of the 16×16×5 subspace
policies by dual RREF kernels and evaluates the A⊗B tensor quotient
through its complete annihilator. A signed-free binary XOR distance
census yields projected length 0/1/2/3/4 in 5/30/315/740/190 policies.
Every all-mode margin a+b+c+e+length−8 is nonnegative; histogram
0/1/2/3/4/5 = 2/93/428/553/188/16. The two tight policies use all
zero or all full subspaces. Thus a rank-deficiency policy is impossible.

The original 17-product binary residual witness plus the four released
products supplies rank 21 in every fiber. Independently verified artifacts
are `audit_F_release4_coverage_independent_result.json` and
`audit_F_release4_matroid_independent_result.json`, with corresponding
Python scripts. Nothing is published or modified outside the branch.
