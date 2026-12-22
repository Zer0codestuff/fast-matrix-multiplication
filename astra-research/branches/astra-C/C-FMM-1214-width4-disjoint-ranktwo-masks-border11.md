# C1214. Eleven-term degeneration for the opposed disjoint rank-two cuts of M(2,2,4)

**Claim.** On the 4×7×7 tensor obtained by applying one physical rank-two cut in each long leg of M(2,2,4), with zero natural overlap, geometric border rank is at most 11 in *every* characteristic. In characteristic other than two the displayed formal degeneration is defined over the base field; in characteristic two it is defined over a field containing F4. This is a masked upper bound, not an ordinary eleven-product tape, a full width-four upper bound, or a proof that 10 is impossible.

## Literal model

Use tensor polynomial notation with independent commuting variables from three different legs (products always represent ordered A,B,C factors). With 1-based indices let \(X=(x_{ik})_{i,k\le2}\), \(B=(B_{kj})_{k\le2,j\le4}\), \(C=(C_{ij})_{i\le2,j\le4}\). Set
\[
B_{22}=-B_{11},\qquad C_{24}=-C_{13},\qquad
T=\sum_{i,k=1}^2\sum_{j=1}^4 x_{ik}B_{kj}C_{ij}.
\]
The two cuts have rank two and are supported on opposite width blocks. Conversely a pair of physical rank-two cuts with zero overlap is isomorphic to this model: the width span of the first cut is two-dimensional and lies in the common kernel of the two width functionals of the opposite cut. At width four they are equal; choose a basis for that span and a complementary two-plane and normalize both independent pairs. Basis changes preserve the shared short tensor factor.

## Four exact products in each half after removing two linked terms

First take widths 1,2. Set \((\alpha,\beta,\gamma)=(B_{11},B_{12},B_{21})\), \(v_1=C_{12}\), \(v_2=C_{21}\), and \(a_1=x_{11},a_2=x_{22}\). For characteristic different from two subtract \(b(a_1v_1+a_2v_2)\), where \(b=\beta+\gamma\). The remainder is the sum of
\[
\begin{aligned}
 &(x_{11}+x_{12})(\alpha+\gamma)(C_{11}-C_{12})/2,\\
 &(x_{11}-x_{12})(\alpha-\gamma)(C_{11}+C_{12})/2,\\
 &(x_{21}-x_{22})(\alpha+\beta)(C_{21}+C_{22})/2,\\
 &(x_{21}+x_{22})(\alpha-\beta)(C_{21}-C_{22})/2 .
\end{aligned}
\]
For characteristic two instead take \(b=\alpha+\beta+\gamma\). For each of the two roots \(\lambda\) of \(\lambda^2+\lambda+1\), set \(\mu=1+\lambda\). The two products to include for each root are
\[
\begin{aligned}
 &(\lambda x_{11}+x_{12})(\alpha+\mu\gamma)(C_{11}+\lambda C_{12}),\\
 &(x_{21}+\lambda x_{22})(\alpha+\mu\beta)(C_{22}+\lambda C_{21}).
\end{aligned}
\]
They give exactly the same residual identity with the characteristic-two choice of \(b\): expand using \(\lambda+\mu=1\), \(\lambda\mu=1\), \(\lambda^2=\mu\), \(\mu^2=\lambda\).

For widths 3,4 transpose \(X\) and exchange the long factors with the width shift \(j\mapsto j+2\) (write every new tensor product again in A,B,C order). This gives four more exact products and two removed terms \(c(a_1u_1+a_2u_2)\), where \(c=C_{14}+C_{23}\) (char 2: add \(C_{13}\)), \(u_1=B_{14}\), \(u_2=B_{23}\). The diagonal short factors \(a_1,a_2\) agree under this transpose.

## Four removed terms become three polar products

Replace the four removed terms by
\[
\varepsilon^{-1}\left[
 a_1(b+\varepsilon u_1)(c+\varepsilon v_1)
 +a_2(b+\varepsilon u_2)(c+\varepsilon v_2)
 -(a_1+a_2)bc\right].
\]
The negative power cancels, the constant term is precisely the four removed terms, and the remaining error is \(\varepsilon(a_1u_1v_1+a_2u_2v_2)\). This elementary cancellation works without dividing by the characteristic; all three generic summands are literal rank-one tensors. Over a finite field the same formal proof is interpreted over the Laurent field or geometric closure, not by a sequence of values in the finite set of points.

Independently adding untreated width blocks gives, e.g., geometric upper 24 at width eight using an **unmasked** width-four border-13 degeneration on its remaining four widths. This secondary corollary assumes that upper tape over the field of interest; it is not the lower-22 boundary of the eight-width mask and not a full width-eight result. Pairing more disjoint opposed width blocks uses 11 per pair by addition and imposes more trace constraints.

## Verification and comparisons

Run \`PYTHONDONTWRITEBYTECODE=1 python3 verify_C1214_disjoint_ranktwo_border11.py\` from this directory. Standalone replay checks 588 ordered slots each over Q and F4, including every zero at exponents −1,0,1. Target degree-zero support = 16, error degree-one support = 2, negative support = 0. It also checks the split identity independently before the polar merge. Generated portable tape: \`C-FMM-1214-WIDTH4-TWO-RANKTWO-MASK-BORDER11-EXACT.json\`. Earlier literal integer split candidate \`C-FMM-1211-WIDTH4-TWO-RANKTWO-SPLIT12.json\` uses 12 ordinary products on the same operator; this is a one-product gain over that bound **in the border model**. The private F831 §4 argument gives lower 10 here, not 11. The separate one-sided trace width-three result C1207 is not used in this proof.

Compared with the inspected primary [Landsberg–Ryder, Sec. 2, BCLR/paired variants](https://arxiv.org/abs/1509.08323) and [Conner–Harper–Landsberg, full formats and BCLR variants](https://arxiv.org/abs/1911.07981): the paired removed entries there are coordinate (physical rank one), whereas each removed linear direction here has physical rank two, invariant under the native GL changes. No matched 11-term tape was identified in these sources. The numerical driver C1213 helped suggest the cluster but plays no role in the certificate. No priority claim or external communication.
