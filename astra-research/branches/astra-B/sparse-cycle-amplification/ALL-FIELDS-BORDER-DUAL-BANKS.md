# Separate border-rank corollary (all label fields)

Do not conflate this with the ordinary exact Hermitian upper bound.
Let q be any prime power defining the same affine incidence labels.
Then the width-two masked tensor admits an explicit integral Laurent
degeneration of length (3q³+q²)/2, and therefore has border rank at
most this integer over any field in the formal degeneration sense.
No condition that the data field have q elements is used. This is
not an ordinary exact product algorithm at that count.

Use the general-slope quotient matching of REVERSAL-NORM-DUAL-BANKS-
THEOREM.md §1 with any bijection f (the identity suffices). Use the
exact tape in PRODUCT-IDENTITY-APPENDIX.md with leaf data (a,b)
scaled by t and remote data (w,x) also scaled by t, keeping the
center data (c,d) and first-point data (u,v) unchanged. Central
products P3=cu and P4=dv are literally unchanged, so remain shared
at every t. Compute the three private products per path in this
scaled tape. Return the central output P3+P4 exactly, and use the
same L,R formulas divided by t but omit H0,H1:

    (P0(t)+P1(t)+P3)/t = au+bv + t·b(w−x)
    (P0(t)+P2(t)+P4)/t = cw+dx − t·(a−b)w.

Each output Laurent expansion has no negative powers after
cancellation and has exactly its specified constant term. All
three private gate factors and both global output routing matrices
have integral Laurent coefficients. There are exactly q² central
banks (each has two products), and q²(q−1)/2 paths (each has three
private products). The length is
(2q²+3q²(q−1)/2=(3q³+q²)/2). This removes the need for any
explicit terminal banks in a **border** construction, in contrast to
ordinary exactness. No numerical evaluation of t at a field element,
polynomial interpolation, or polynomial matrix multiplication is
used for the rank statement.
