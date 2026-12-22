# Independent audit of C909 §§1–2 and parameter interface

Read ../astra-C/C-FMM-909-binary-label-polynomial-affine-mask.md
(relative to the branch root). Result: **PASS in the stated scope**.

1. The pole of x_i is simple initially. On the extension a solution of
   y^4+y=x_i^4/(x_i^3+1) has negative valuation and the RHS has pole
   order e above the base place. Hence 4 divides e, e=4, and the pole
   remains simple; degree4 and residue degree1 establish the full F2
   constant field and the unique rational branch. Base extension to
   F16 yields the usual tower. From the displayed genus formula both
   adjacent ratios for t≥1 are \(4+3/(4^t-1)\le5\).
2. The 12 values x1 outside F4 have nonzero trace to F4. The RHS is
   their nonzero norm divided by that trace, lies in F4*, and has
   exactly four separable trace preimages outside F4. These values
   continue to split at every stage; the first coordinate alone
   forces constant-Frobenius orbit length four, so the count
   \(3·4^{j-1}\) of degree-four places is sound. For degree m place:
   Hasse–Weil at each proper divisor m bounds removed points by
   \(O((g+1)m2^{m/2})\); this is little-o of \(2^m\) at chosen g.
3. For n=floor(g/2), total degree G=4n. B−G has degree 2g−1;
   A−G has degree m−8n−2g≥2g−1. E injects A+B by −1 degree;
   Riemann–Roch subtraction gives the full 4n evaluation rank,
   hence later affine feasibility and independent random blocks.
   \(\dim L(A)=m-b-g\) and exact affine F2-codimension
   \(2(b+g)+8n=16n+6g-2\). The basis element omega may be any
   basis of the residue-field quadratic extension. Multiplication
   by lambda∈K acts coordinatewise and the products are literally
   specializations of \(L(A)L(B)⊂L(A+B)\); arbitrary outside linear
   extensions of the evaluations create no compatibility issue.
4. Norm-one additive Fourier: if trace value t'≠0 the polynomial
   of a candidate with given norm either splits over K (two x
   contributing to the Kloosterman count, no non-K conjugate pair)
   or is irreducible (two points on the norm fibre, no split x).
   At t'=0 its double root in the perfect field K contributes
   one to each count. Thus the sum of multiplicities is always
   two and the nontrivial additive Fourier coefficient is minus
   Kloosterman. Orthogonality yields \((r+1)2^{-c}-2\sqrt r>0\);
   the slack \(m/2-c\ge2g+2\) is uniform.
5. The code d/n→1/8 fits the ordinary binary Gilbert radius n/4;
   S-density \(\binom n{\lceil n/4\rceil}2^{-8\lceil n/4\rceil}
   \le2^{-n}\). d≤g/16 and n≥g/2−1 yield \(3d-n≤-5g/16+1\).
   The conclusion fits all large even binary label degrees with
   positive data-width exponent independent of the data ring.
   Zero global offset in the unsymmetric intercept does not by
   itself create an unwanted matching diagonal; the pair is
   subtracted only when its label indices differ in that matching.
