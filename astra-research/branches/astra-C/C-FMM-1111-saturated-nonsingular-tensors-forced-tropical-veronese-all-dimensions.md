# C1111. Any saturated nonsingular formal bilinear tensor has one forced tropical rational-normal-curve configuration, in every dimension

Let \(d\ge3\), \(N=2d-1\). Suppose a formal tensor over \(K((\varepsilon))\) is a sum of \(N\) rank-one terms and its integral specialization is a nonsingular bilinear map \(K^d\times K^d\to K^d\): multiplication by any nonzero vector on either side is invertible. This includes any \(d\)-dimensional division algebra, associative or not, and also the dual cyclic contractions are nonsingular (fixed nonzero output functional and a nonzero first input see a surjective linear map of the second input). Normalize each coefficient column primitive, with scalar weights \(w_i\). Then there is a **unique** rational pair potential \(p_{ij}\), shared across all three roles, such that in every role
\[
  \begin{split}
   \nu\|A_I^{\wedge(d-1)}\|&=\sum_{i<j\in I}p_{ij}\quad (|I|=d-1),\\
   \nu\det A_J&=\sum_{i<j\in J}p_{ij}\quad (|J|=d),\\
   \nu(w_i)&=-\sum_{j\ne i}p_{ij}.
  \end{split}
\]
The potential is a tropical rank-two Plücker vector. Thus the two common tables are the valuations of the degree-\((d-2)\) and degree-\((d-1)\) rational normal curves on a single auxiliary projective line configuration (as in C1110). This is a necessary valuation-only statement; it does not assert that the original factor configurations lie on rational normal curves or that the tensor is associative or commutative.

## 1. Nonsingular cuts in general d

The usual dimension-count proof of the \(2d-1\) lower bound is useful here: eliminate any \(d-1\) chosen coefficient linear forms with a nonzero input. Its primitive lift has invertible residue contraction, requiring at least \(d\) surviving rank-one matrices. Thus the \(N\) slots in this hypothesis are exactly saturated. In particular every \(d\)-column determinant of every role is nonzero generically (cut the complementary \(d-1\) slots in another role and factor the invertible contraction). Smaller subsets are independent as well.

Let \(m=d-1\), \(K_a(I)\) be the valuation of the content of the \(m\)-wedge, \(D_a(J)\) the \(d\)-determinant valuation, and \(v_i=\nu(w_i)\). Cut disjoint \(m\)-sets \(I,H\) in modes \(a,b\), leaving one index \(k\). Division of the residue and primitive input annihilators imply
\[
 v_k+D_a(I+k)-K_a(I)+D_b(H+k)-K_b(H)=0. \tag{1}
\]
Compare using mode \(b\) or \(c\) for the second cut: \(D_b(J)-K_b(J-k)=D_c(J)-K_c(J-k)\) for every \(J,k\in J\). Differences \(K_b-K_c\) are the same on adjacent \(m\)-sets and thus globally constant; corresponding \(D_b-D_c\) are the same constants.

A single \(m\)-cut in mode \(a\) leaves \(d\) rank-one matrices with unit contraction determinant. Substitute (1) into each of the \(d\) surviving evaluations using \(b\) as comparison role; with \(J\) the complement this yields
\[
 (1-d)D_b(J)+D_c(J)+\sum_{i\in J}K_b(J-i)=0.
\]
Use either of the other modes as \(c\) with \(b\) fixed, so the duplicate equations force equality of their \(D\)'s; cycling shows all role \(D\)'s and thus all \(K\)'s are identical. We obtain
\[
      (d-2)D(J)=\sum_{i\in J}K(J-i).
\]
Replacing \(D\) in (1), we learn that for each fixed distinguished \(k\), the quantity
\[
 (m-2)(K(I)+K(H))
 -\sum_{i\in I}K((I-i)+k)
 -\sum_{j\in H}K((H-j)+k) \tag{2}
\]
is independent of the complementary \(m\)-sets \(I,H\) of the other \(2m\) labels. Valuations are numbers in characteristic zero throughout, unrelated to the characteristic of \(K\).

## 2. Analytic general-rank solution of the invariant linear constraints

Over \(\mathbb Q\) the permutation module of functions on the \(m\)-subsets of \(N=2m+1\) labels is multiplicity-free, with irreducible levels \(j=0,\ldots,m\) of shape \((N-j,j)\) by Young's rule. Equivalently, the level-\(j\) component consists of harmonic multilinear polynomials of degree \(j\) restricted to the slice. See [Filmus, *An orthogonal basis for functions over a slice of the Boolean hypercube*](https://arxiv.org/abs/1406.0142), and the Johnson scheme decomposition. The degree-at-most-two subspace is exactly the span of pair incidences \(1_{i,j\in I}\): each single-label incidence is \((m-1)^{-1}\sum_{j\ne i}1_{i,j\in I}\), and constants likewise. Every such function satisfies (2) by expansion. Since constraints are invariant under all permutations, their solution subspace is a sum of entire levels (multiplicity-free plus semisimplicity).

To exclude a level \(j\ge3\), choose \(j\) disjoint marked pairs \((a_i,b_i)\), and test the nonzero harmonic function
\[
    K_j(I)=\prod_{i=1}^{j}(1_{a_i\in I}-1_{b_i\in I}).
\]
It belongs to level \(j\): it has degree \(j\), and is orthogonal to every lower-degree monomial by flipping a marked pair not occurring in that monomial. It is nonzero because one can choose one element from each pair and complete to an \(m\)-set.

For **even** \(j\ge4\), take the distinguished \(k\) outside all marked pairs, and take complementary sets \(I,H\) with one element of each pair on each side. Then \(K_j(H)=K_j(I)=\pm1\), and the sums obtained by injecting \(k\) have exactly \(m-j\) nonzero summands per side, each its original value. Expression (2) is \(2(j-2)K_j(I)\), which changes upon swapping the placement of one marked pair. Therefore that level is excluded.

For **odd** \(j\ge3\), take distinguished \(k=a_1\) and put \(b_1\in I\), choosing one element of every other marked pair on each side. If \(Q\) is the sign product of the other \(j-1\) pairs on \(I\), then \(K_j(I)=-Q,\ K_j(H)=0\), and the sign product for those pairs on \(H\) is \(Q\). In the injection sum on \(I\) only removing \(b_1\) contributes \(Q\). In the injection sum on \(H\) removing any unmarked label contributes \(Q\), with \(m-j+1\) such labels; other removals contribute zero. Expression (2) is \(-(2m-j)Q\), again variable on swapping another pair. Thus every higher odd level is excluded too. The solution space is exactly the degree-two incidence span. Its unique pair coefficients \(p_{ij}\) follow either from the dimension \(\binom N2\) of levels \(0,1,2\), or by counting pair appearances in total, one-label and two-label incidence sums (the elementary inversion of C1110 generalizes). Substitute into (1) to obtain the displayed scalar pole formula; the determinant formula follows from \((d-2)D=\sum K\).

## 3. Tropical conclusion and comparison

For a fixed \(d-2\) common index set disjoint from four labels \(i,j,k,l\) (possible since \(2d-1\ge d+2\)), the actual Plücker relation of the coefficient \(d\)-frame and the pair-additive \(D\) imply the minimum of \(p_{ij}+p_{kl},p_{ik}+p_{jl},p_{il}+p_{jk}\) is repeated. Thus the auxiliary projective line exists by the explicit ultrametric construction in C1110. The rise to the two consecutive Veronese determinant tables is homogeneous Vandermonde.

The tree/four-point and weighted Veronese maps are classical: [Speyer–Sturmfels](https://arxiv.org/abs/math/0304218) and [Caminata–Giansiracusa–Moon–Schaffler, Props. 4.3–4.4](https://arxiv.org/abs/2005.02629). We claim the **forcing interface from saturated formal nonsingularity**, not either of those ingredients. No comprehensive historical priority is asserted. For \(d=4\), this avoids the small exact rank-14 certificate C1109 while supplying an independent mathematical explanation of its rank.
