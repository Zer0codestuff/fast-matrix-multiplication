# F416 — Reduce the geometric above-half CW gap to 32 fixed sites

The F415 pinching construction needs only 32 sites with a sharper routing. For all sufficiently large w and any prescribed prime p, there are balanced **integer-weight** CW tensors with 32 mode dimensions \(w+2\), concise geometrically, exact split/geometric border \(w+2\) in characteristic p, and geometric border over C at least
\[
                        16w+2+\lceil16w/257\rceil .
\]
This is not a literal binary or dense MM theorem. It reuses F415's Hermitian isotropic deficit, converse pencil realization, and lattice-density specialization. The change is an explicit 16-slot pinching overlap \(\rho\le31/32\) without the composition list of 16 symplectic unitaries.

Start with Hastings' four symmetrically paired w-square unitaries contracting the traceless Hilbert–Schmidt norm to ≤7/8 at sufficiently large w, as in F415. Use **six** nonidentity slots: the four symplectic doubles \(\operatorname{diag}(U,\bar U)\), the phase \(P=\operatorname{diag}(iI,-iI)\), and \(J_0=\begin{psmallmatrix}0&I\\-I&0\end{psmallmatrix}\). The other ten slots carry signed identities. For zero shift, the adjoint-conjugation average is selfadjoint on matrix Hilbert space: the original four are inverse-paired and \(\operatorname{Ad}P,\operatorname{Ad}J_0\) are involutions since both squares are \(-I\). It preserves the following orthogonal spaces on traceless matrices:
* The two diagonal traceless blocks have adjusted norm at most \((10+4(7/8)+2)/16=31/32\). Doubled expander acts separately and J_0 interchanges the blocks.
* The diagonal scalar difference has eigenvalue \((10+4+1-1)/16=14/16\).
* Offdiagonal blocks have spectrum in \([(10-4-1-1)/16,(10+4-1+1)/16]=[1/4,7/8]\) because conjugation by P is minus identity there, and the other nonidentity summands are selfadjoint contractions in aggregate.

For nonzero shifts take \(G=\mathbb F_2^4\), \(C=\{x_1=0\}\), \(d=e_3\) and \(q(x)=x_1x_3+x_2x_4\). Put the six nonidentity slots on \(C\setminus\{0,d\}\). Place signed identities \((-1)^{q(x)}I\) at the other ten slots. For \(h\notin C\), the two all-identity pairs from 0 to h and from d to d+h have opposite products because the polar of q at (d,h) is 1. For \(h\in C\setminus\{0,d\}\), both ends of all pairs in the eight-point other coset are identities and product signs are balanced there (the polar at h is nonconstant on C). For h=d, each of the eight outside points has negative product and the 0,d pair is positive. Ordered pairs occur twice, so there are at least two of each sign in every nonzero shift. The four terms cancel and all remaining left-right unitary actions have norm one; thus \(\rho_h\le3/4\) for all h≠0. The Walsh overlap decomposition and two-projection angle bound are unchanged. In F415's inequality use N=32w and \(1-\rho\ge1/32\) to obtain the stated linear additive term.

Compared with the F415 128-site bound, the relative excess per total generator is the same \(1/514\). No claim that 32 sites are minimal; the five-site literal F412 remains special for real versus complex, not this geometric above-half result. No publication.

