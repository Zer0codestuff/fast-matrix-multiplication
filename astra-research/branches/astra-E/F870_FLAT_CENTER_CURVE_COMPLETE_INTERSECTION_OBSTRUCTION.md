# F870. A flat ambient complete-intersection hull of the true centers would close the pure chart

Private exact bridge, with its missing hypothesis explicit. It explains what extra global input would defeat even the degree-bounded opposite graph F869. Consider a putative saturated full width-eight arc, with its 24 true short-term centers in P³_R. Suppose there is a projective DVR-flat curve W⊂P³_R whose generic fiber contains all centers and whose special fiber is the pure major divisor Γ=(4,4) on the rank-one quadric D, scheme-theoretically the complete intersection (2,4). Then the arc is impossible. Same criterion with any (2,k) flat complete-intersection special fiber, any width and any putative length r<4t. No assumption on poles and no use of semicontinuity of ordinary tensor rank.

## 1. A quadric lifts off the special complete intersection

Flatness of W and P³_R implies flatness of its ideal sheaf I_W and identifies its reduction with I_Γ. As Γ is a projective complete intersection, I_Γ has resolution

    0 → O(-k-2) → O(-2) ⊕ O(-k) → I_Γ → 0.

In P³, H¹ and H² of all line bundles vanish, hence H¹(I_Γ(2))=0. By cohomology/base change or successive formal lifting and Grothendieck existence, the defining degree-two polynomial q of D lifts to a global section q_R of I_W(2). Explicitly the first-order obstruction at each step lies in H¹(I_Γ(2)) since I_W is flat. The lifted quadric is smooth over the generic field: its polar bilinear matrix is invertible modulo ε and hence invertible over R (all chars including 2). Thus every primitive short center a_i of the actual generic term list lies exactly on q_R.

## 2. Bounded short transformation puts every generic short center on the standard Segre

There is a common G∈GL₄(R), G≡I mod ε after completing, with q_R(G a)=q(a) exactly up to the fixed scalar convention, where q is standard determinant. Indeed at each order the derivative of q under a short linear change is a^T J E a where J is the invertible polar form. This spans all quadratics by allowing an arbitrary (e.g. triangular) J E, including char2. Inductively correct order by order in the complete DVR. After inverse short transport, the resulting tensor still has exact native special value and the same r terms over the fraction field, but each generic short a_i is an actual rank-one physical matrix (not just to a bounded jet). Cross flattening across its split physical indices has rank at most r, whereas its native special matrix is I of size 4t, whose determinant is a unit. Contradiction.

## 3. What remains unproved

F869 supplies a flat (4,4) curve on the abstract parameter quadric, with all projected centers on it. That is NOT the ambient P³_R curve W required here. The multiple spectral normal sheets, arbitrary normal-coordinate action and transition functions may obstruct taking the correct one globally, and arbitrary short center normals need not lie on ANY common smooth quadric. Nor does the vertical special Ext¹ curve imply an ambient DVR-flat curve: the actual Ext support generically consists only of finitely many points and has vertical torsion. Replacing it by a flat complete-intersection hull is a real additional theorem, not a consequence of F747's UCT.

A useful target is to construct the flat hull from the global native Schur action on the rank-one line quotients of the proper graph, so that the local normal eigenvalue on the determinant curve glues as an ambient section. If achieved, the lifting argument above removes even arbitrarily high poles. At present neither this gluing nor such a hull is justified. This note is a bridge/target, not another lower-rank claim.
