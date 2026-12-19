# A growing gap for one-mode Koszul flattenings of three-slice tensors

**Theorem.** For every \(n\ge16\) divisible by four there is a specified integer tensor \(T_n\) of format \(3\times n\times n\) with geometric border rank at least \(\lfloor11n/8\rfloor\), although the strongest bound from any ordinary one-mode Koszul flattening of \(T_n\), including arbitrary factorwise linear projections, is exactly \(5n/4\). The gap is at least \(\lfloor n/8\rfloor\). The coordinates have a deterministic polynomial-size integer arithmetic circuit, not a polynomial bound on their binary lengths. This result does not concern general linear or polynomial flattenings; in particular, its scope differs from [Lovitz's linear-flattening separation for cubic tensors](https://arxiv.org/abs/2610.08504).

## 1. The large family with a small commutator

More generally, over characteristic zero consider triples with invertible first slice,
\[
 (R,AR,BR),\qquad \operatorname{rank}[A,B]=s,\quad 2\le s<n,
\]
on the open subset where \(A\) has distinct eigenvalues. The closure of this family is irreducible of dimension
\[
 D=3n^2-(n-s)^2.
\]
To see this, diagonalize \(A\). Off-diagonal entries of \(B\) are identified via multiplication by the nonzero differences of the eigenvalues with the entries of a zero-diagonal matrix \(M=[A,B]\); the diagonal of \(B\) is free. Factor \(M=UV^{\mathsf T}\), with \(U,V\) of size \(n\times s\). Each row pair \((u_i,v_i)\) satisfies \(u_i\cdot v_i=0\). Since \(s\ge2\), this equation defines an irreducible hypersurface of dimension \(2s-1\); the row-pair parameter space is irreducible. The open subset in which both factors have rank \(s\) is nonempty: take \(M\) to be an \(s\)-cycle permutation on the leading \(s\) coordinates and zero elsewhere. Over each such \(M\), the fiber of factorization is precisely a basis change in \(\mathrm{GL}_s\). Thus the rank-\(s\), zero-diagonal matrix space has dimension \(n(2s-1)-s^2\). Adding the \(n\) free diagonal coordinates of \(B\), the \(n^2\)-dimensional choices of \(A\), and the \(n^2\)-dimensional choices of \(R\) gives the formula.

At \(s=n/2\), set \(q=\lfloor11n/8\rfloor-1\). Then \(D=11n^2/4>q(2n+1)\), whereas \(q(2n+1)\) bounds the dimension of the border-rank-\(q\) locus. This already proves the border-rank assertion for a generic member of the small-commutator family. Section 3 specifies an integer member; it does not rely on testing random samples for border rank.

## 2. Every ordinary Koszul bound on the same tensor

The \(p=1\) Koszul flattening on the three-slice factor, after normalizing \(R\) to the identity, has block matrix
\[
 \begin{bmatrix}0&-B&A\\ B&0&-I\\ -A&I&0\end{bmatrix}.
\]
The lower two block equations set the second and third input components to \(A\) and \(B\) times the first respectively, and the first equation reduces to \([A,B]\) times that component. So the flattening rank is \(2n+s\), and one simple tensor contributes at most two. The other wedge degrees on the three-slice factor give an ordinary flattening bound at most \(n\). A projection of the three-slice factor to dimension at most two gives bounds at most \(n\) at all wedge degrees. Projecting one or both large factors at wedge degree one with the three-slice factor unchanged cannot increase Koszul rank and does not change the rank-two normalization on simple tensors in the projected format.

When wedging on either large factor, let \(h\) denote its projected dimension and \(p\) the wedge degree. The other factors have dimensions at most \(n\) and \(3\). A simple tensor contributes \(\binom{h-1}{p}\) matrix rank at most, and the source and target dimensions bound the normalized rank by
\[
 \min\left(\frac{nh}{h-p},\frac{3h}{p+1}\right)
\]
or the same expression with \(n,3\) swapped. This is less than \(n+3\): otherwise adding the two bounds on \(h-p\) and \(p+1\) would give \(h+1\le h\). This covers all wedge degrees and arbitrary linear projections, after reducing to their image dimensions. Thus for \(s=n/2\) and \(n\ge16\), the exact strongest bound is \(n+s/2=5n/4\).

## 3. A specified integer family, without searching for a certificate

Here is a polynomial parametrization \(\Psi\) dense in the family of Section 1. All entries described as variables are ordered row-major in the following groups: the diagonal vector \(\lambda\), unit lower/upper triangular strict entries \(L,U_0\), the matrix \(R\), the matrix \(U\) of row vectors \(u_i\), the \(n(s-1)\) coefficients \(w_{ij}\), then a diagonal vector \(b\). Put \(P=LU_0\), \(D_\lambda=\operatorname{diag}(\lambda)\), and let
\[
 v_{i1}=-\sum_{j=2}^{s}u_{ij}w_{ij},\qquad
 v_{ij}=u_{i1}w_{ij}\quad(j\ge2),\qquad M=UV^{\mathsf T}.
\]
This covers the dense open factor chart \(u_{i1}\ne0\). Let \(\Delta=\prod_{i<j}(\lambda_i-\lambda_j)\). Set \(W_{ii}=\Delta b_i\), \(W_{ij}=\Delta M_{ij}/(\lambda_i-\lambda_j)\) off-diagonal, where the quotient is the product with the indicated factor removed, with its sign. The polynomial output is
\[
 \Psi=(\Delta R,\;\Delta P D_\lambda P^{-1}R,\;P W P^{-1}R).
\]
Here \(P^{-1}\) is polynomial because both factors are unit triangular. The change of basis \(P\) covers a dense set of eigenbases modulo diagonal rescaling: on the ordinary LU open chart one can absorb the diagonal part of the upper factor into the eigenbasis-column scalings. Off-diagonal coefficients and row factors vary freely on the indicated open loci. The factor \(\Delta\) in the first slice does not restrict its freely variable invertible value.

Write \(p_0=q(2n+1)\) and take the integer bounds
\[
 d_0=1+\max\{p_0,D!\,4^{p_0}\},\quad
 d_1=\binom n2+2n+8,\quad K=2^{\binom n2+4n}n^5,
\]
\[
 S=(4d_0)^{p_0},\quad
 \eta=S^2+d_0S(q+1)+d_0K+S+(n+s)^3,\quad
 B_0=1+\max\{d_1d_0,n,3s,{\textstyle\binom n2}\}.
\]
Assign the \(j\)-th variable, starting at \(j=0\), the positive integer \(x_j=2^{\eta B_0^{j}}\). The desired tensor is \(\Psi(x)\). Each \(\Psi\) coordinate has degree at most \(d_1\) and sum of absolute coefficients at most \(K\). A unit triangular inverse entry has coefficient sum at most \(2^n\) by enumerating monotone paths. Coordinates of \(P\) and \(P^{-1}\) therefore have coefficient sums at most \(n\) and \(n2^{2n}\), respectively; \(\Delta\) contributes \(2^{\binom n2}\), and an entry of \(M\) at most \(2s\). Ordinary matrix multiplication and the triangle inequality give the stated bounds.

For the proof that this fixed specialization works, choose any \(D\) algebraically independent ambient coordinate functions on the family. Such a subset exists because all ambient coordinates generate its function field. The number of their monomials of total degree at most \(d_0\) is at least \(d_0^D/D!\). Substitute a sum of \(q\) simple tensors with first coordinates of the second and third factors normalized to one. This polynomially parametrizes a dense subset of the rank-\(q\) locus, using \(p_0\) coordinates, and each original tensor coordinate is a sum of \(q\) monomials of degree at most three. The dimension of possible substituted polynomials of degree at most \(3d_0\) in those coordinates is
\[
 H=\binom{p_0+3d_0}{p_0}\le (4d_0)^{p_0}=S < d_0^D/D!.
\]
Their integer coefficient matrix therefore has a nonzero integer dependence with support at most \(H+1\), and coefficients of modulus at most \(H!q^{d_0 H}\) (take maximal independent columns and use determinants). This gives a nonzero polynomial \(f\) vanishing on the border-rank-\(q\) locus, but not on the family, by algebraic independence. Its composition \(f\circ\Psi\) is nonzero and has coefficient sum at most \((H+1)H!q^{d_0 H}K^{d_0}\). This is strictly less than \(2^\eta\), since \(\log_2(H+1)\le S\), \(\log_2(H!)\le S^2\), and \(\log_2 q\le q\).

Substituting \(x_j=t^{B_0^j}\) separates every monomial of \(f\circ\Psi\) by base-\(B_0\) expansion. Hence the integer univariate polynomial obtained is nonzero, and at \(t=2^\eta\) its leading term dominates the sum of all lower terms. The same argument applies separately to \(\Delta\), \(\det R\), and the leading \(s\times s\) minor of \(M\): each is nonzero, has degree less than \(B_0\), and its coefficient sum is less than \(2^\eta\) (use the determinant expansion and the coefficient bound \(2s\) for \(M\)). The \(s\times s\) minor is nonzero on the row chart because the cyclic-permutation example is a rank-\(s\) point of the irreducible factor space and the chart is dense. This verifies the nonzero tests that characterize the exact commutator rank and guarantee a certificate \(f(T_n)\ne0\). Nothing about \(f\) needs to be found by the generator. The bit lengths of \(d_0,\eta,B_0\) and \(\eta B_0^j\) are polynomial in \(n\); repeated squaring yields the claimed arithmetic circuits but expands to entries with impractically large bit lengths.

The separation is between one family of flattening certificates and border rank for explicit general three-slice bilinear tensors, not for the ordinary matrix multiplication tensor.

## Short randomized coordinates and exact replay

For a polynomial-bit alternative, choose each parameter independently and uniformly from any integer interval of length \(N>d_1d_0+n+3s+\binom n2\). The nonzero polynomial \((f\circ\Psi)\det R\,\Delta\,\det M_{[s],[s]}\) has total degree at most that bound. The polynomial grid bound gives the simultaneous guarantees with probability at least \(1-(d_1d_0+n+3s+\binom n2)/N\). Taking \(N\) a power of two greater than twice this bound gives success probability above one half; a bigger interval approaches one. Entries then have polynomial bit length. This is a proved probability guarantee, not a way to certify an individual short sample.

Run `python3 -B verify.py` to reproduce the [eight exact prime-field checks of the deterministic integer circuit](results.json), including the exact rank of the whole \(3n\)-by-\(3n\) Koszul flattening as independently assembled from the three actual slices. These checks cover \(n=16,20,24,32\) and two prime fields. They check the claimed commutator and flattening ranks for those reductions; the characteristic-zero border rank lower bound follows from Section 3, not from modular rank computations.
