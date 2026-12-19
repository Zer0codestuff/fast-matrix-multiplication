# Color-pattern obstruction for grid + row/column parity + 3 global outputs
This is a structural lemma for the output family of D212/D213 with the 20 grid rays, four all-ones physical row parities, five all-ones physical column parities, and three unspecified global output vectors, each surviving all standard row- and column-complement restrictions. It is not a rank lower bound for arbitrary output forms.

Rank slack one (D210) gives one annihilator color u_i∈F₂²\{0} for each row and v_j∈F₂²\{0} for each column. Restricting A to row i along u_i annihilates every product other than its five grid slots and row parity. Restricting B to column j along v_j similarly leaves only four grid slots and its column parity. At the intersection the sole possible product is grid slot (i,j). Let α_ij and β_ij be its evaluations on these two directions. Then α_ij β_ij=u_i·v_j. The row slice equations imply α_ij has at most one zero in each row; otherwise the same row-parity B factor would be forced to two distinct B-coordinate forms. Likewise β_ij has at most one zero per column.

Thus an orthogonal m×n complete color rectangle has m n zeros to cover by at most m row-zero flags plus n column-zero flags. In particular 2×3 or 3×2 such rectangles are impossible.

## Nonorthogonal rectangles: quotient and twisted swap
When u_i·v_j=1, α_ij=β_ij=1. The row/column slice equations then explicitly determine the grid factors at this corner:
  A_ij = v_j supported on row i + S_j,
  B_ij = u_i supported on column j + R_i,
where S_j and R_i are fixed vectors for that column and row respectively (scaled column/row parity forms). In the confinement coordinates along each A row and B column, S_j and R_i are ordinary vectors of length 4 and 5.

Consider a nonorthogonal rectangle I×J with r rows and c columns. First suppose both colors constant there. Evaluate each A-row coefficient on the color perpendicular to v, and each B-column coefficient on the color perpendicular to u. On grid factors in that rectangle the distinguished supported summands vanish, so in these coordinates only S_j⊗R_i survives. The target coefficient pairing is still 1. Restrict output tests to zero row- and column-sums inside I×J. This kills all parity W terms and leaves a linear map
  Δ(X) = X − f Xᵀ gᵀ
on X in X0⊗Y0, dim X0=r−1, dim Y0=c−1, where f sends column labels to S_j restricted to these rows and g sends row labels to R_i restricted to these columns. Its image lies in the span of at most three rank-one dyads from the global outputs.

If only the row color u is constant and the compatible columns have two colors, evaluate B on the color perpendicular to u and A on a fixed color which pairs to 1 with that B test color. The extra distinguished A summand becomes a bit depending only on the column's color times the unit row vector. Requiring each test row additionally annihilate this bit pattern on J kills these extra contributions. The analogous Δ then applies on dimensions r−1 and c−2. Interchanging roles gives dimensions r−2 and c−1 when the column color is constant and rows vary between compatible colors.

## Rank and equality obstruction
For fixed matrices X of the twisted swap, let X_* be the span of all their column spaces and Y_* the span of all their row spaces. Because X=f Xᵀ gᵀ, X_*⊆f(Y_*) and Y_*⊆g(X_*). These inclusions imply equal dimensions and both restrictions f,g are isomorphisms between X_*,Y_*; write that dimension d. Identify the two spaces via f. The fixed condition becomes F = R Fᵀ for an invertible d×d matrix R (or its transpose-conjugate equivalent). For d=1,2,3 the exact D221 census shows fixed dimensions at most 1,3,6 respectively, with equality only at R=I.

Therefore on a domain of dimensions a×b, a,b≤4 with min(a,b)≤3, the rank of Δ is at least a b−min(a,b)(min(a,b)+1)/2. When this exceeds 3, the three global outputs are insufficient. Two equality cases also exclude:
- 3×3 domain: possible rank 3 requires d=3 and identity twist. Then the image is the 3-dimensional alternating matrix space, with no nonzero rank-one matrices. It cannot be the span of three rank-one globals.
- 2×3 (or 3×2): at possible rank 3, d=2 and the twist on the stable 2×2 block is identity. The image is (λ J + h xᵀ | x), with J the 2×2 off-diagonal form, x in the stable two-space, and h an arbitrary image of the remaining domain basis vector (possibly outside that space). The exact finite 4-bit ambient census in D221 finds that rank-one points span dimension at most two, never the full three-dimensional image. So three rank-one globals cannot suffice here either.

Consequences: no monochromatic compatible 3×4 or 4×3 rectangle; no four identical row colors (there can be at most one orthogonal column, and four compatible columns are already enough); three identical row colors require an orthogonal column somewhere; four identical column colors require an orthogonal row. Also at least one orthogonal corner is necessary. For the last statement, if all pairings are nonzero then at least one side is monochromatic (two different row colors share only one compatible column color). Four identical row colors are excluded; if the five column colors are all identical and rows vary, the dimensions are 2×4 and give rank at least 5.

D222 implements these consequences as redundant SAT clauses. D223 further splits canonical color patterns using the inner GL₂ action, physical permutations of rows/columns, and the remaining symmetric tie when row multiplicities are 2,1,1. A satisfiable solution of the reduced quotient would still need an exact full-output lift. No cryptographic primitive is being targeted.
