# F759. A formal-lift obstruction for paired degree profiles at arbitrary even width

Internal candidate extension of audited F756. It does not exclude arbitrary even-width saturation. In a width-t saturation (t even) take the paired width-torus-fixed Quot limits as in F756. Write the nonzero rank-one kernel factors as I_{Z_j}(−a_j,−b_j) in their respective width slots. The a_j,b_j are nonnegative divisor degrees on the quadric and Z_j finite; lengths are nonnegative. Let (a,b) be the total left first Chern class of the normalized quotient, equal to the right by F747, and let r=t/2.

Then necessarily **a≥4, b≥4**. Indeed F747 forces both≥3. If a=3, the left K-class reads
```
  Σ a_j b_j − Σ length(Z_j) = 3b = ab.
```
Since Σ a_j b_j≤(Σ a_j)(Σ b_j), equality forces no punctual discrepancies, and the positive totals lie on the same unique width slot (3,b); a mismatched pair of nonzero degrees would make the cross sum positive. The other r−1 left kernel slots are full O and the r non-kernel slots zero. With S=O_D(0,−b) in the sole modified block, the formal induction F756 applies verbatim; details below. If b=3 apply the swapped version to the right. This yields a new profile restriction even for widths not solved by F756.

More generally, on either side **one full O kernel slot and all nonconstant slots of the following type** suffice to exclude a saturation:
```
 Z_j empty, a_j>0, b_j>0, max(a_j,b_j)≥3
```
(on that side use its natural L=O(3,0) orientation, swapping rulers for the right). These are enough hypotheses, not claimed necessary. The source J=j₀ maps in F756 are then all the truly full F_w blocks, and the remaining k_low maps from the plain and modified widths again account exactly for Hom(Q,complement).

## Good modified block check

For a single such slot P=ker(F_w→i_*L|Γ) with Γ of class (a_j,b_j), the small quotient in 0→G_w→P→i_*S→0 is S=O_D(3−a_j,−b_j). Suppress subscripts. Hom(Q,i_*S)=0 since Q* embeds in O^4 and the second degree of S is negative. Hom(Λ²Q,i_*S)=H⁰ Q_D(2−a,−1−b)=0: when a≥2 this is immediate from the twisted Euler sequence and h¹ of its source vanishing; when a=1, injectivity on H¹ of O_D(0,−2−b)→O_D(1,−1−b)^4 follows by Künneth and surjectivity of v0,v1 multiplication of binary forms of degree b−1 to degree b (b≥1). Consequently Hom(F_w,P)=0 and Hom(G_w,P) has dimension 4.

Again Ext¹(i_*L,P)=H⁰(P|D(−1,2)). The Tor sequence now starts with O_D(−a,−b), which has both H⁰/H¹ zero, and ends with O_D(2−a,2−b), which has H⁰ zero when max(a,b)≥3. Hence h⁰ equals h⁰ G_w|D(−1,2)=4 irrespective of Γ. This gives injectivity of Ext¹(F_w,P)→Ext¹(G_w,P) via the same exact sequence. Hom and Ext tests apply independently to the direct sum of all good/unchanged blocks, giving F756 upstairs. This verifies in particular the single (3,b) and swapped (a,3) cases.

At t=8 this leaves total (a,b)=(4,4); the raw sum requirements permit on each side either an allocation (4,3)+(0,1), (3,4)+(1,0) with no punctual defect, or a single (4,4) divisor plus total length-4 punctual discrepancy. The mixed small divisor and punctual profiles do **not** satisfy the sufficient good-block test; no t8 lower above 24 is claimed here.
