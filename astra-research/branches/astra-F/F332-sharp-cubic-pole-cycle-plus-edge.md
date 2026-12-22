# F332 — Sharp cubic conditioning at minimum border count for every even cycle plus a disjoint edge

Take a connected bipartite core graph with \(D_A\) vertices and \(D_A\) edges (unicyclic) such that at least one of its two sides has no leaf (every vertex of that side has ≥2 distinct neighbors). Adjoin one disjoint single edge with two new vertices. This includes every even cycle of length at least four plus a disjoint edge. For the graph's literal 0/1 matrix-vector pencil \(xI+\sum y_e E_e\), the minimum border product count is \(D=D_A+2=p+1\) and exact count is \(D+p\) by F328. At the minimum **the sharp amplitude is \(\Theta(\varepsilon^{-3})\)** over both real and complex coefficients, also with rational/Gaussian-rational availability. This closes the lower/upper gap of F331 on the smallest disconnected cyclic example \(K_{2,2}\sqcup K_2\) (6 products in dimension 6) and on this infinite family. F327 gives sharp worst first model accuracy \(\Theta(u^{1/4})\) for actual isolated-product RNE at this count, with exact linear maps and native-field continuum or high-precision inputs. This is not a result for general disconnected graphs, all positive count slack, fully rounded hardware, or unrestricted MM.

The new step is that **every normalized slice eigenvalue is \(O(\varepsilon)\)** in an arbitrary simultaneous diagonalization near this target, including the single-edge slice where ordinary Jordan pseudospectral consideration gives only \(O(\sqrt\varepsilon)\). The highly nonnormal complement cannot be dropped by assuming its output spectral projector is near orthogonal; the anisotropic graph construction below supplies exactly the weaker estimate needed.

## 1. Commutator identities and all core slice eigenvalues

For a length-\(D\) approximate tape, its near-identity first slice is invertible. Multiplying right by that inverse normalizes the x slice to I; the edge slices \(K_e=N_e+E_e\), \(N_e=E_{a_e,b_e}\), satisfy \(\|E_e\|\le C\varepsilon\) and are simultaneously diagonalizable by shared invertible mode factors (F325). In particular all their commutators vanish. Use \(U_A,V_A\) for the two physical sides of the core and \(u_B,v_B\) for the sites of the added edge. By transposing the pencil if necessary arrange that every core vertex in \(V_A\) has ≥2 neighbors.

Since all target products \(N_e N_f=0\), the commutator identity has linear part \([N_f,E_e]+[E_f,N_e]=O(\varepsilon^2)\). For fixed core edge \(e\), any physical V-side vertex \(b\) has an incident edge \(f\) with \(a_f\ne a_e\) (for \(v_B\) use the B edge; for core vertices use the no-leaf side). Evaluate the linear commutator at row \(a_f\), column \(j\) in the U side. It equals solely \(E_e[b,j]\), since the competing two terms involving right multiplication by a matrix unit have V-side columns, and the term with left multiplication by \(N_e\) has different row. Hence the whole V←U error block of every core slice is \(O(\varepsilon^2)\). Conjugating by the physical diagonal with weight 1 on U and \(\varepsilon\) on V divides this block by \(\varepsilon\), multiplies the leading upper-right square-zero block by \(\varepsilon\), and leaves the other O(\(\varepsilon\)) blocks diagonal-scaled uniformly; the conjugated matrix has norm \(O(\varepsilon)\). Therefore every core eigenvalue is \(O(\varepsilon)\).

For the B slice \(K_B\), the same commutator evaluated at row \(a_f\) for a core edge f, column in \(U_A\) or \(u_B\), gives \(E_B[b_f,j]=O(\varepsilon^2)\). This yields the suppression \(E_B[V_A,U_A],E_B[V_A,u_B]=O(\varepsilon^2)\). Evaluated at row \(v_B\), column \(b_f\), it gives \(-E_B[v_B,a_f]=O(\varepsilon^2)\), so \(E_B[v_B,U_A]\) is also suppressed. No supposition on \(E_B[v_B,u_B]\) is made.

## 2. A B-slice outlier would separate an impossible core diagonalization

Suppose along a sequence \(\varepsilon\downarrow0\) the B slice has an eigenvalue \(\lambda\) with \(m=|\lambda|\) and \(m/\varepsilon\to\infty\). It is enough to work over \(\mathbb C\), including for real tapes; \(m\to0\) since the limit is nilpotent. Rescale physical basis by \(S=\operatorname{diag}(1_{U_A},\varepsilon I_{V_A},1_{u_B},m_{v_B})\) and write
\[
  S^{-1}K_B S=\begin{pmatrix}X&G\\ H&Y\end{pmatrix}
\]
in core/edge block order. The three suppression identities above and the ordinary error sizes give
\[
 \|X\|\le C\varepsilon,\quad\|G\|\le C m,\quad\|H\|\le C\varepsilon,\qquad
 Y=\begin{pmatrix}O(\varepsilon)&m(1+O(\varepsilon))\\ y&O(\varepsilon)\end{pmatrix}.
\]
Here \(G\) can be as large as \(O(m)\); in particular the V_A←\(v_B\) error is not silently discarded. At the outlier \(\lambda\), the Schur complement relative to \(\lambda I-X\) gives a singular \(2\times2\) matrix \(\lambda I-Y-H(\lambda I-X)^{-1}G\), with its additional correction of norm \(O(\varepsilon)\). Taking the determinant in that block yields \(y=\lambda^2/m+O(\varepsilon)\). Thus \(Y/m\) is uniformly close to \(\begin{psmallmatrix}0&1\\(\lambda/m)^2&0\end{psmallmatrix}\). The latter has both eigenvalues on the unit circle, and on \(|z|=m/2\) the resolvent \(R_Y(z)\) is \(O(1/m)\) by the explicit \(2\times2\) determinant bounded away from zero after normalization. The two eigenvalues of \(Y\) are outside this contour, for instance by homotopy on the same uniformly invertible circle.

On the same contour the upper-left block of the full resolvent is
\[
 R_{AA}=(zI-X-GR_YH)^{-1}=z^{-1}I+O(\varepsilon/m^2)
\]
because the total correction to \(zI\) is \(O(\varepsilon)\). Also \(R_{BA}=R_Y H R_{AA}=O(\varepsilon/m^2)\); \(R_{BB}=R_Y+R_Y H R_{AA} G R_Y=R_Y+O(\varepsilon/m^2)\). If \(P\) is the corresponding Riesz projection inside this circle, integration gives \(P_{AA}=I+O(\varepsilon/m)\), \(P_{BA}=O(\varepsilon/m)\), and \(P_{BB}=O(\varepsilon/m)\) because the integral of \(R_Y\) is zero. Its trace is the integer \(D_A\) for sufficiently small \(\varepsilon/m\). The image projects isomorphically to the core and is the graph with scaled graph map \(P_{BA}P_{AA}^{-1}=O(\varepsilon/m)\). Undoing \(S\) gives an unscaled physical graph map \(L\) of norm \(O(1/m)\) (the core inverse scale costs \(1/\varepsilon\), the B output scale is ≤1).

The small spectral subspace is the span of a subset of the common eigenvectors of the full tuple, so each restricted core operator is still jointly diagonalizable there. Via projection of this graph to the physical core, that restriction is
\[
  K_e^{AA}+K_e^{AB}L\ \longrightarrow\ N_e^{AA},
  \qquad e\text{ a core edge},
\]
since \(K_e^{AB}=O(\varepsilon)\) in physical coordinates and \(\varepsilon/m\to0\). Appending the exact identity gives an approximate simultaneously diagonalizable core pencil with only \(D_A\) products. This contradicts the core's left flattening rank \(1+D_A\) (one identity and \(D_A\) independent edge slices). It is enough that approximation is in the complex field. No claim that the full projection \(P\) is near orthogonal was needed, nor that the unscaled graph norm tends to zero. This proves \(|\lambda|\le C\varepsilon\) for all B-slice eigenvalues, uniformly over near rank-\(D\) approximants by the sequence contradiction.

## 3. Cubic lower from component deficit and small eigenprofiles

Use the actual rank-one projectors \(P_t\) of the common eigenbasis, normalized first-slice contributions from the tape (\(\|P_t\|_F\le C\Gamma\), where \(\Gamma\) is maximum original atom amplitude). For all physical edge slots across the two components collect their entries in the \(p\times D\) array \(F\). Then \(F\mathbf 1=0\), and \(F\Lambda=I_p+O(\varepsilon)\), where \(\Lambda_{t,e}\) is the eigenvalue of \(K_e\) on term \(t\). We have just shown \(\|\Lambda\|\le C\varepsilon\). The \(p\) rows of \(F\) span the hyperplane of vectors summing to zero, so every cross-component matrix row of projector entries is an \(O(\varepsilon)\) linear combination of F exactly as in F331. Assign a projector to the component attaining its largest physical edge entry; no column of F vanishes. The other component's block then has all entries \(O(\varepsilon^2\Gamma)\) by rank-one products of two crossed entries divided by that largest edge.

One of the two components \(i\) is assigned \(r_i\le p_i\) terms, since \(D=p_A+p_B+1\). Let \(F_i^{\rm own}\) be its edge-row submatrix on assigned terms, and \(\Lambda_i^{\rm own}\) the matching eigenprofiles. The other terms contribute at most \(O(\varepsilon^3\Gamma)\) to the component's \(I_{p_i}+O(\varepsilon)\) slice-readout. If \(\Gamma\le c_0\varepsilon^{-3}\) for a sufficiently small fixed \(c_0\), then \(F_i^{\rm own}\Lambda_i^{\rm own}\) is invertible with bounded inverse. This forces \(r_i=p_i\), and
\[
 \|(F_i^{\rm own})^{-1}\|
 =\|\Lambda_i^{\rm own}(F_i^{\rm own}\Lambda_i^{\rm own})^{-1}\|
 \le C\varepsilon .
\]
But row sums satisfy \(F_i^{\rm own}\mathbf1=-F_i^{\rm other}\mathbf1=O(\varepsilon^2\Gamma)\). Multiplying by the inverse forces \(\|\mathbf1\|\le C'\varepsilon^3\Gamma\), a contradiction for still smaller \(c_0\). Thus every approximating tape has \(\Gamma\gtrsim\varepsilon^{-3}\). This argument does not assume which component is deficient or that a limiting term assignment stabilizes. The upper with the same exponent is F331's explicit circuit-tape construction.

## Replay and limits

Run `python3 f332-replay/check_cycle_cubic_and_linear_commutators.py`. It checks 774 exact linear commutator readbacks and the exact cubic time-parameter tapes for cycles \(C_4,C_6,C_8,C_{10}\) each with one disjoint edge at two scales (6224 nonidentity edge-slice coefficients, plus the identity checks). The finite replay does not substitute for the analytic Riesz argument. Prior general spectral perturbation and matrix-pencil equivalence are standard (see [Demmel's lecture](https://people.eecs.berkeley.edu/~demmel/ma221_Fall10/Lectures/Lecture_16.html) and [de Silva–Lim](https://arxiv.org/abs/math/0607647)); the targeted outlier-to-forbidden-core projection argument is the decisive new step here. No priority claim beyond the checked scope, no publication.
