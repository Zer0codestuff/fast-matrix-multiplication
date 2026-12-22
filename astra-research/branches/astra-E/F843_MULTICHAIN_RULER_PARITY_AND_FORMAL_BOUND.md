# F843. Unified multi-chain parity and paired-Chern obstruction

Private candidate generalizing F835/F838 to arbitrary numbers of independent forward and backward chains, with exact characteristic-free shape. Let T consist of full M_n and f forward, g reversed positive singular-pencil Kronecker chains; each chain is on a physical short ruler of the corresponding family for the native quadric. The rulers within one family MAY differ or coincide. Long supports are independent. Require f+g=2h even. Put d=sum of all chain lengths, δ=(f−g)/2. Standard projected Koszul gives geometric border rank≥r=3n+d+h, as generic rank 6n+2d+2h is even. If equality holds, necessarily

    n >= |δ|,   n≡δ (mod 2),   n+h>=7.

In fact for a fixed equal-rank paired special fiber with p retained forward chain lines and q retained backward chain lines (on their respective paired sides), one needs n+h>=6+p+q. Thus any geometry violating these necessary conditions has lower r+1. This includes many new high-length companion formats but not the full width-eight problem or a general addition theorem; no claim for odd numbers of chains.

## 1. K-classes and parity

Use F835's characteristic-free actual chain image Q^k/O^(k−1), torsion-free wide coker C_k, and swapped coker free O(1)^(k−1) + ruler torsion O_ℓ(1−k), where plus here means exact class/extension, not presumed splitting. Use F750 exactly at saturation, including recovery of the actual torsion-free native coker by equal-rank surjection. Left active (normalized by L) is a quotient of O_D^n plus the g reverse line modules O_ℓ(1−k) (L is trivial on those rulings). Right uses L' and the forward ones. Let d_rev be the sum of reverse lengths. Relative to the standard full-M_n active class of F747, the left K-class change on X is

    d_rev ( [U]−[Q]+[O]−[O(1)] )
      + (f+h)[O] − h[Q] + g[O(1)].

To check: forward image contribution f,d_f is d_f[Q]−(d_f−f)[O]; reverse ambient uses d_rev U targets, its recovered free part is (d_rev−g)[O(1)], and the increased term-image subtraction uses d+h copies of [Q]−[O]. The parenthesized class is minus one point on P³ by Euler/Koszul. Without truncating the term image, the change in ch₁,₂,₃ on X has coefficients

    (−δ, (h+g)/2, −d_rev−δ/6).

By GRR as in F838 the left active rank on D is (n−δ)/2, total first Chern degree after normalizing increases by h, and its normalized ch₂ is

    ch₂(E_L)=−3 B_L−sum_{reverse}(k−1).

Likewise right rank (n+δ)/2, total degree n+h, and ch₂(E_R)=−3 A_R−sum_{forward}(k−1). Ranks exclude n<|δ| and parity failure.

## 2. Equality of paired determinant cycles and separate kernel positivity

Fix by the old width torus with all chain blocks independently scaled. Then the special objects split, the ordinary normalized torsion-free determinant contributions are trivial because each ordinary label is rank zero or the whole O_D, and the chains have no generic rank on D. Compare divisorial cycles via F821/F838 even if multiple chain modules are supported on precisely the same curve: local UCT lengths add by block, each wide chain side is the locally free actual image with zero Ext¹ and dual gap exactly the retained ruler line on the other side, while each narrow side contributes its retained curve module length to Ext¹ and no paired gap on its own block. The ordinary widths obey F747. Hence the normalized divisorial classes are equal (A,B), with A+B=n+h.

If a ruler line summand survives generically it is retained in full, because a rank-zero submodule of a line bundle on the integral ruler vanishes. Otherwise it contributes at most punctual length. Let q count retained reverse lines on the left, p retained forward ones on the right, and let v_L,v_R be respective punctual contributions of all non-retained chain lines. The ordinary left quotient then has c1=(A−q,B) and ch₂=−3B−sum_{reverse not retained}(k−1)−v_L. It is an actual quotient of O_D^n. Right is analogously an actual ordinary quotient with c1=(A,B−p). Positivity F747 gives

    B(A−q−3) >= sum_{reverse not retained}(k−1)+v_L,
    A(B−p−3) >= sum_{forward not retained}(k−1)+v_R.

Since A+B=n+h>0 in any nonempty tensor under consideration, neither A nor B can vanish. Thus A≥q+3, B≥p+3 and n+h≥6+p+q.

## 3. Formal obstruction at n+h=6

In that equality case A=B=3, p=q=v_L=v_R=0, and every chain has length1. The left ordinary kernel has c₂ of its dual zero, no punctual defects, rank ρ=(n+δ)/2 >=1 (the determinant of a zero kernel could not be positive). Width splitting forces a single major line of class (3,3), the other ρ−1 nonzero slots full. The full high targets consist of the ρ−1 ordinary full U², and all g narrow reverse targets U (their active original ruler Quot is killed). There are exactly 2(ρ−1)+g=n+h−2=4 copies of U. The forward chain image summands in the low targets are plain copies of Q, since their torsion-free native cokers are fully recovered. Other low pieces are old plain copies and the sole ordinary major with quotient O_D(0,-3).

Apply F756 using the standard Ext test for each old high width against the major. For a narrow high target U, its actual test Q²→U is the full-width native map followed by a fixed split output projection, because its two short directions span one physical ruler. The split-projector pullback on Ext is injective into Ext from U², followed by the same F756 native injective test, exactly as F831. Tests against all plain targets and high targets have Ext¹ zero. Hom spanning on the low targets follows from full native plain maps and the major Euler vanishing; the added forward plain Q sources give their identity map. Thus the compatible formal lifting produces a nonzero morphism U→generic direct-term image, impossible. This excludes the equality n+h=6 and completes the stated necessary conditions.

When h=0, the condition n>=7 with parity even recovers the first-new-width logic of F756 (odd widths already fail). When h=1, δ=0 gives opposite F835, and δ=±1 gives the same-direction exclusion F838. In the case n+h=0 the zero tensor is excluded from the statement, as usual. The proof deliberately does not enforce disjoint ruler locations; it needs the long-leg character blocks to be disjoint.
