# F808. Two-plane cut test, and why raw term-limit separation can all fail

Private supplements to F807. No new unconditional width-eight bound.

## 1. Exact two-plane cut test

Quotient the B and C legs of full \(\langle2,2,t\rangle\) by two-dimensional spaces with respective bases \(b_1,b_2\) and \(c_1,c_2\). Put \(S_{ij}=\operatorname{contr}_W(b_i,c_j)\), the two-by-two physical matrix in the F807 convention. For invertible center α, the surviving square projected Koszul operator of size \(6t-6\) is invertible exactly when
\[
  \det_{6\times6}\big(L(S_{ij}\alpha)\big)_{i,j=1,2}\ne0,\qquad
  L\begin{pmatrix}a&b\\c&d\end{pmatrix}=
    \begin{pmatrix}-b&-d&0\\c&0&a\\a+d&c&b\end{pmatrix}.
\]
This is the same inverse-image intersection calculation as F807, now deleting six source and six target dimensions. To normalize α to I take \(g_U=\alpha^{-1}\), \(g_V=I\) in the physical two-leg action, so S transforms to \(S\alpha\). No choice of a generic factorization of α is needed. The determinant is a homogeneous polynomial of degree six in the entries of α. Nonzero polynomial means one invertible center works, and gives masked geometric border rank at least \(3t-3\) by ordinary rank. In a hypothetical width-eight length24 arc, deleting two generic actual terms by B plane and two *distinct* others by C plane gives a masked limit of border rank≤20. Thus every such disjoint term-plane limit must make this degree-six polynomial identically zero. This tests pair-plane limits, not just individual normalized lines.

## 2. A genuine full-MM coalescence barrier, not a counterexample at rank24

For t≥4, start with any fixed exact algorithm for full \(\langle2,2,t\rangle\) (e.g. at t8, four Strassen blocks give 28 products). Precompose with a generic **common width stabilizer** basis change, then act by a one-parameter diagonal width dilation with distinct strictly ordered valuations. The resulting exact decomposition still computes the same full matrix multiplication tensor at every nonzero parameter.

The width basis can be chosen so that the projection of every independent B-factor pair to the first two width slots is injective, and likewise every independent C-factor pair to the last two slots. To prove nonemptiness of each individual condition, view the pair as two independent linear maps from the width dual to a two-dimensional physical space. Select a first covector where one nonzero map does not vanish. If their responses already independent one covector suffices. Otherwise the scalar proportionality is now fixed, and choose a second covector on which the maps fail that proportionality. Thus a rank-two restriction exists for any one pair. This is a Zariski-open condition on width basis; there are finitely many pairs, the width-basis variety is irreducible, and the same argument applies contragrediently on C. Nonzero single C-factors can similarly be required to have nonzero last-slot projection.

With valuation order favoring the first slots on B and last slots on C, the normalized Plücker limit of every such B pair lies inside the first two width slots: at least one pair of its projection coordinates survives there, and every exterior monomial using a later slot has strictly worse weight than some surviving one inside. More precisely, if both first-slot physical coordinates form a nonzero leading minor it wins; otherwise the best possible next minor uses one first-slot and one second-slot coordinate, or both second-slot coordinates if the entire first slot is zero. In the latter case no minor with a first-slot or earlier weight exists at all. The C argument is dual. For t≥4 these two limiting width supports are disjoint, so every \(S_{ij}\) in §1 is zero. Every disjoint two-plane cut fails the test, and every two-B/one-C cut fails F807's good conditions. The same effect can be obtained with a large-separation sequence of weights if avoiding any ties.

This is an actual exact full-MM target, not an arbitrary weak tensor whose factors artificially coalesce. It deliberately does not meet the length24 hypothesis. It shows why the proposed inference cannot follow generically from fixed full-MM shape, independent term spans, or the absence of approximation error. A successful use of the cut criterion must exploit the specific minimal budget or allow a controlled stabilizer renormalization justified by the arc errors.
