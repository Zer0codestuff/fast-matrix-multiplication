# C963 — Full matching-based width lift for formal quadratic-product complexity

**General theorem.** For any bipartite graph mask G with maximum matching size μ and integers \(w\ge b\ge1\), over any field,
\[
   Q_2(T_{G,w}) \ \ge\ Q_2(T_{G,b})+(w-b)\mu .
\]
Here \(Q_2\) is the paid product count for formal quadratic tapes, equivalently formal arbitrary-depth division-free multiplication count at this output degree. This extends the *ordinary bilinear* input rank-lift to mixed gates; one cannot get it by assuming one original gate contributes at most one independent B-arm. The matching polarization plus Rado's theorem supplies the distinct-gate selection. Functional F₂ is not asserted.

## Proof

Let the width-w tape contain r products of homogeneous linear forms (degree-2 parts suffice). Take a matching and scalar-contract the output by summing its μ edge outputs. In the B input space let D be the space of the \(w-b\) discarded lane directions at matched physical columns only, so \(d=\dim D=(w-b)\mu\). For the scalar contraction the bilinear pairing A×D has full column rank d: distinct discarded lane occurrences at the matched row endpoints give independent coefficients.

Project each gate's two linear forms to \(D^*\). For any set J of gate indices, let \(S_J\subset D^*\) span the projected forms of J. Restrict B to \(U_J=\operatorname{ann}(S_J)\subseteq D\), of dimension \(d-\dim S_J\); keep A arbitrary. Then products of J are pure A. Subtract their scalar-chosen contributions and polarize the remaining homogeneous quadratic polynomial. Its block matrix on \(A\oplus U_J\) is
\[
  \begin{pmatrix} S & M\\ M^{\mathsf T} & 0\end{pmatrix},
\]
with M full column rank \(\dim U_J\) and S arbitrary. Its rank is at least \(2\dim U_J\) (restrict A to a matching independent row minor). Each remaining one-product polar form has rank at most two, also in char 2. Hence
\[
              r-|J|\ \ge\ d-\dim S_J
\]
for every J. The condition for J empty already ensures \(r\ge d\).

By the vector-matroid version of [Rado's independent representatives theorem](https://doi.org/10.1112/jlms/s1-17.4.132), these inequalities give d independent projected forms drawn from distinct gates, at most one selected per gate. To see the precise partial form, adjoin the same \(r-d\) dummy independent vectors in a disjoint space to every pair of projected forms. Rado's full condition for J is then \(\dim S_J+r-d\ge|J|\), the inequality just proved. A full independent system must use exactly d true representatives, since they are in a d-space and at most \(r-d\) dummy ones can be used.

Now **first restrict A to the retained b lanes** (the target depends only on the matching b B lanes). The selected original gate forms still have independent projections on D, unaffected by the A restriction. Their span is disjoint from the retained coordinate form space, since all retained forms project to zero on D. Quotient the input-dual space by this span, so the exact width-b target remains unchanged in an injected copy of its formal polynomial space. The selected d gates vanish, one chosen arm at each. Any other leftover deleted B input directions can be projected away while fixing all retained forms. Consequently \(Q_2(T_{G,b})\le r-d\), as claimed. This is a linear quotient of input *forms*, not an unauthorized projection of one gate's two arms at once.

## Consequences with C960

For a balanced D-regular graph, μ=N. Insert b=2 and C960, for centered adjacency ratio θ=λ/D:
\[
 Q_2(T_{G,w})\ge E+wN-O\!\left(N[D^{-1/4}+\theta^{2/3}]\right),\qquad w\ge2.
\]
The bound and error are uniform over w (no fixed-width assumption); sharpness at w=2 follows from Winograd, not a sharp claim for w>2.

If h coordinate edges are deleted from the D-regular parent, one of its D perfect matchings retains at least \(N-h/D\) edges (decompose into perfect matchings by successive Hall). Set \(\varepsilon=h/(ND)\) and use C960 §8 at b=2 to get
\[
 Q_2(T_{\mathrm{retained},w})\ge
 E-h+wN-(w-2)h/D
 -O\!\left(N[D^{-1/4}+\theta^{2/3}+\sqrt{\varepsilon}]\right).
\]
No reliance on an arbitrary linear output quotient. For w=2 this recovers the uniform-in-deletion quantitative C960 variant. No publication.
