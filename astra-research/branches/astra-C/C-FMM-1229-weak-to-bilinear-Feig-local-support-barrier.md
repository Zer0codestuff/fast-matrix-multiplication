# C1229. Why direct Feig polarization does not make the width-eight border 25 algorithm

For commutative variables a,b,c,d and lane inputs x_j,y_j, the weakly bilinear/ordinary quadratic 3n+1 arithmetic template is elementary:
\[
 p_j=x_j(y_j-a),\quad
 q_j=(x_j+b)y_j,\quad
 r_j=(x_j+d)(y_j+c-a),\quad
 g=d(c-a).
\]
Then the two desired outputs are q_j−p_j and r_j−p_j−g. A product such as p_j is not ordered bilinear in the physical matrix-vs-column split. The similar Feig count is a weak/nonbilinear complexity result, not a primary contradiction to CHL's separate full border-rank conjecture. This shape of the weak identity suggests a very tangible candidate for bilinear degeneration: replace three per-lane products by arbitrary formal rank-one factors, plus one genuinely shared gate, but retain local output routing. That transfer cannot work.

**Model barrier (all fields).** Suppose every output lane has at most three products whose C factors are supported in its two-coordinate output pair, and all other products are classified as shared. For a Laurent degeneration approximating full M_(2,2,n), at least n shared products are necessary if one uses at most three local products at *every* lane. In particular a 3n+1 scheme preserving the Feig-like output routing is impossible for n≥2, irrespective of how much the B factors mix input lanes or how large the pole order is. More generally the count of allowed deficient lanes is at most the number of shared products.

**Proof.** Over the Laurent field take the span of B factors of the shared products; its Grassmannian limit G is defined over the residue field and has dimension at most the shared count. Take an integral split quotient \(\pi(t):B\to B/G(t)\) with special fibre \(B/G\) (saturate the row span in the free DVR lattice). If G has zero intersection with the two-dimensional independent physical input space \(B_j\) of some deficient lane j, project the output to lane j and apply this moving quotient on B. All shared products vanish identically, and all other lanes' local products vanish, leaving at most three rank-one products for t≠0. The specialized target is a single-column genuine matrix product since \(\pi(0)|_{B_j}\) is injective, and its short-factor flattening rank is four (its four slices are independent coordinate dyads). Contradiction to closedness of the rank-three flattening bound. Therefore every deficient lane requires \(G\cap B_j\ne0\), and the independent input lanes make their sum direct; their count is at most \(\dim G\). This argument never assumes independent initial shared heads: it uses the limit of their entire span, so coalescing poles do not evade it.

The result does not apply to algorithms whose “local” products have nonzero output spill to other lanes before specializing, nor to a different allowed input split (where some weak gates become genuinely bilinear). It does not show lower bound 26 or higher on width-eight border rank. It simply kills a literal tempting polarization of the 3n+1 count.

Primary comparison: Ephraim Feig, [*Minimal algorithms for bilinear forms may have divisions*](https://www.academia.edu/739360/Minimal_algorithms_for_bilinear_forms_may_have_divisions), J. Algorithms 4 (1983), for the separate weak-complexity model; [Conner–Harper–Landsberg](https://arxiv.org/abs/1911.07981), discussion at Thm 1.3, for bilinear border rank. The identity above and the scoped barrier are proved directly, so do not depend on transferring a historical formula or its exact provenance.
