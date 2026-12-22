# The common-output 12×12×8 packet has exact rank 21 in every characteristic

The output of the packet is `(A1 B1 + A3 B3, A2 B2 + A3 B3)`, where all six 2×2 input matrices are independent. Work over an extension field with a scalar (lambda
otin{0,-1}) (this extension is harmless for a lower bound, including over F₂). Project its output pair to the first block plus (lambda) times the second. The resulting single output is
[
  A_1B_1+lambda A_2B_2+(1+lambda)A_3B_3
  =[A_1quad lambda A_2quad (1+lambda)A_3]
    egin{bmatrix}B_1\B_2\B_3end{bmatrix}.
]
All three weights are units. Thus the restriction is exactly the ordinary matrix multiplication tensor (langle2,6,2angle), not just an embedded subset of its monomials. Matrix multiplication mode symmetry gives rank (R(langle2,2,6angle)).

The external theorem needed is Yaroslav Shitov, [Determining the tensor rank of (2,2,m) matrix multiplication with GPT-5.6 Sol](https://doi.org/10.13140/RG.2.2.29432.61441), August 2026, Eq. (1.4) and Theorem 2 proved in §§3–4: (R_F(langle2,2,mangle)=lceil7m/2ceil) over an arbitrary field. Independent primary restatement with proof: Jason Yang, [arXiv:2609.14393v3](https://arxiv.org/html/2609.14393v3#S2), §2. Some secondary tabulations give outdated ranges for width 6. This is ordinary rank, not geometric border rank, and is consistent with the previously checked geometric border rank nineteen for width 6.

For an audit of the dependency, take the normalized operator decomposition (AZ=W D(A)B(Z)) with diagonals (D) and full-rank encoding (B). Work over the algebraic closure, choose a rank-one covector test generically and act by the two physical basis changes so that (D(E_{11})) is invertible. Let (U) denote the (m)-dimensional second-row inputs. The subspace (J=D(E_{11})B(U)) lies in (ker W) with dimension (m). Writing (phi(v)=E_{12}v), send (vin U) to the pair of classes (D(E_{12})B(v)-D(E_{11})B(phi(v))) and (D(E_{21})B(v)) modulo (J). Both representatives are in the kernel. If the two are in (J), multiply the first relation by (D(E_{21})) and the second by (D(E_{12})) and subtract. Diagonal commutation and invertibility of (D(E_{11})) allow application of (W) to the remaining relation. It equates (E_{21}phi(v)=v) in the second row to a vector in the first row, hence (v=0). Therefore (mle2(dimker W-m)=2(r-3m)), confirming the lower theorem and its characteristic-independence. Grouping pairs by Strassen and the last column by four scalar products provides the matching upper.

Consequently any ordinary exact algorithm for this packet needs 21 products, and three separate Strassen formulas attain it even integrally. D1050's proposed replacement of all sixteen triples by 20-product independently computed packets (8³ in 320) is ruled out, not merely in a neighborhood. This does not preclude coordinated recompression across multiple triples or other constructions for 8³. D1056–D1058 are now exploratory conditional bounds or component information, not needed for this exact rank.

More generally if a tensor computes ((sum_i v_{ji} A_iB_i)_j) for independent pairs (A_i,B_i) of 2×2 matrices and every scalar column (v_i
e0), a generic output combination avoids all of the finitely many hyperplanes (v_i^perp). This yields (langle2,2,2kangle) after rescaling, and the same theorem shows exact rank (7k), for arbitrary number (k) of products and arbitrary overlap pattern in these scalar output placements.
