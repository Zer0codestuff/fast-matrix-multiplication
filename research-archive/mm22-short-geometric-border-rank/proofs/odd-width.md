# Odd-width lower bound in every characteristic

For odd positive \(t\), the geometric border rank of the full unmasked tensor \(\langle 2,2,tangle\) is at least \(3t+1\) over the algebraic closure of every field. This is not an ordinary-rank bound nor a square-multiplication exponent statement.

## 1. Balanced factorization test on normalized commutator minors

Let T be a three-tensor whose matrix slices are n×n. Work where a selected contraction T0 is invertible, and write S_x=T_x T0^{-1}. Suppose geometric border rank ≤n+s, with 2s≤n. Fix any three-dimensional parameter subspace W for normalized slices, and identify C(α)=[S_x,S_y] when α=x∧y ∈Λ²W (the bracket is bilinear alternating so extends linearly). For a selected 2s×2s row/column minor of C(α), its homogeneous polynomial in the three coordinates of α must factor as the product of two homogeneous degree-s forms (including zero).

Proof first for exact rank ≤n+s. Pad the factorization to r=n+s terms if necessary (allow zero columns in a formal parametrization). At a generic exact-rank parametrization all first factors are nonzero on the fixed T0 contraction, and its matrix is invertible. This open subset is dense in the parameter space whenever the invertible-slice chart is nonempty (equivalently one can first take generic slice T0 and clear denominators). Normalize to get S_x=A D_x B with A:n×r, B:r×n, D_x diagonal, AB=I_n, all D_x commute. Write I_r−BA=H K where H:r×s, K:s×r and KH=I_s. This is possible because BA is an idempotent of rank n, and use any basis of the complementary image. Set U_x=A D_x H and V_x=K D_x B. Then
  [S_x,S_y] = U_y V_x − U_x V_y.
For fixed sets I,J of 2s rows and columns, Cauchy–Binet in exactly inner dimension 2s gives
  det C(x∧y)[I,J] = det [U_y[I,:] , -U_x[I,:]]
                    · det [V_x[:,J]; V_y[:,J]].
The sign convention can equally be placed in the second matrix.

Both factors are polynomial in the pair (x,y) and under a GL2 change of ordered pair multiply by det(GL2)^s: concatenate two s-column blocks, or stack two s-row blocks, so a change is a block mixing by a Kronecker product with I_s. In particular for fixed α≠0 the factors are uniquely defined independent of the oriented basis x,y of its plane. Every nonzero α in Λ²W when dim W=3 is decomposable. To see the factors are a single polynomial in α, on the chart α_12≠0 write x=e1−(α_23/α_12)e3 and y=α_12 e2+α_13 e3. This gives a rational function with denominator only a power of α_12; the analogous charts give denominators only powers of other Plücker coordinates, and they agree by determinant-one basis invariance. Unique factorization of the polynomial ring removes denominators. Scaling α by λ can be achieved by scaling y only, yielding homogeneity of degree s. This avoids reliance on an unproved polynomial descent or on every bivector being decomposable in larger spaces.

Finally, the cone of balanced products of degree-s forms (plus zero) is Zariski closed: its projectivization is the image of the product of two projective spaces under the polynomial multiplication morphism, hence closed by projectivity. The map from the invertible-contraction tensor chart to coefficients of the tested minor is regular (normalization only inverts det T0). The exact-rank dense open parametrization result therefore holds on the entire secant closure intersected with this chart. More explicitly, exact rank ≤n+s tensors are parametrized by sums of n+s rank-one tensors; the within-parametrization failures of the chosen nonzero first coefficients or invertibility are proper Zariski-closed sets, so their complement image stays dense in the secant whenever the latter meets this chart. This avoids assuming a commuting extension bounded along the border degeneration. For a known invertible exact-rank input, the same statement also follows by continuous change of the normalizing contraction to a generic one.

## 2. Apply the test to multiplication

For full width \(t\) the normalized slices are \(L\otimes I_t\) for 2×2 matrices \(L\), since the normalizing contraction is \(L=I_2\). Apply §1 with \(n=2t,s=t\). Use the slice subspace with basis E=E12, F=E21, G=E11. Direct multiplication gives
  [E,F] = H = diag(1,-1),  [F,G] = F,  [G,E] = E.
This holds, in particular, when H is the identity in characteristic two. In the corresponding three bivector coordinates a,b,c the normalized commutator is
  (a H + b F + c E) tensor I_t,
with determinant q(a,b,c)^t for q=-a^2-bc. The ternary projective conic q=0 is smooth over every algebraically closed field: the b,c derivatives force c=b=0, but at any such projective point a is nonzero and q is nonzero, regardless of the a derivative. A projective plane conic which splits into degree-one factors is singular (the two lines intersect, including a repeated line). Thus q is irreducible in every characteristic. If t is odd, q^t still cannot be a balanced product of two degree-t forms.

The classical commuting compression and commutator rank bound are prior, e.g. [Landsberg–Manivel](https://arxiv.org/abs/math/0601097), §3. The extra constraint here is the balanced factorization of the homogeneous determinant across a whole 3-dimensional slice subspace. The test allows the even-width factorization and is not by itself an even-width lower bound.
