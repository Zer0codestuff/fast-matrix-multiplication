# Continuous antichains at minimum geometric border rank

Let \(K\) have characteristic different from two. Given \(n\ge4\) distinct points \(P_i=[a_i:b_i]\) of \(\mathbf P^1(K)\), define the commutative algebra \(A_P\) with basis \(1,x_1,\ldots,x_n,z,w\). The nonzero radical products are
\[
                            x_i^2=a_i z+b_i w .
\]
This gives a family of concise multiplication tensors of format \((n+3)^3\) and geometric border rank \(n+3\).

**Theorem.** A geometric comparison of the multiplication tensors of \(A_P\) and \(A_{P'}\), even after any equal tensor power, any common finite nonzero tensor factor, and any common independent additive summand, requires the unordered \(P,P'\) to be projectively equivalent over \(\overline K\). Equivalence over \(\overline K\) gives geometric equivalence after scalar extension, with no return. In particular already at format \(7^3\) there is a continuous algebraically closed characteristic-zero family of pairwise incomparable minimum-border-rank tensors, indexed by cross-ratio orbits of four points. Over every infinite field of odd characteristic there are infinitely many such base-defined tensors.

## 1. Extract the degree-one square-zero scheme from an arbitrary comparison

We use the following facts about a concise trilinear tensor \(T\). The paired-end algebra on two modes is the intersection of the images of their two injective slice-action maps. The second partner uses opposite composition. This algebra tensors under physical tensor products, since for subspaces of two separate vector spaces the corresponding tensor intersections factor (choose linear complements). It takes products on independent sums, since off-diagonal paired actions have incompatible third-mode supports. For an algebra multiplication tensor, taking the two inputs and plugging in units identifies the paired algebra with the algebra or its opposite.

Trim returns to their supports over the algebraic closure, and write \(C=Z(\mathcal E(D))\), \(F=Z(\mathcal E(E))\) for the centers of the paired return algebras. Omit \(F\) if there is no additive return. Write \(A=A_P\), \(B=A_{P'}\), and let \(m\ge1\) be the number of copies compared. The paired dimensions tie in the proposed orbit-closure arc. A unit pivot minor and vanishing of the larger generic minors give a free paired algebra order over a complete discrete valuation ring, with the exact two fibers. Its center has the same constant-rank property, since \(Z(S\otimes U)=S\otimes Z(U)\) for commutative \(S\). Thus there is a finite free commutative order with fibers
\[
                  (A^{\otimes m}\otimes C)\times F,\qquad
                  (B^{\otimes m}\otimes C)\times F.                  \tag{1}
\]
The usual curve-selection justification can be phrased after algebraic closure: normalize a curve through the prescribed orbit-closure point, and allow a valued finite extension for the generic orbit lift. The two generic paired-mode changes of coordinates are invertible. No pole or monomial restriction is used.

The number of local factors of the two fibers in (1) agrees. Lift all special orthogonal idempotents in the complete center order. They are nonzero and split the generic fiber into exactly its local blocks, by the count. In each resulting local matched block the generic residue character, with values in the fraction field, is integral on the finite algebra, hence lands in the valuation ring. It reduces to the unique special residue character. Its kernel is free and provides both radicals. Each radical-power dimension can only drop, by the rank inequalities for products of a basis of this kernel. On the other hand, the global sums of these dimensions over the local factors agree between (1)'s two fibers. Indeed \(A\) and \(B\) have the same graded radical dimensions \((1,n,2)\), and for split local commutative algebras the associated graded of the tensor product is the tensor product of the associated gradeds. To see the last statement, the radical is \(J_1\otimes U_2+U_1\otimes J_2\), with quotient the ground field; its \(r\)-th power is the sum of the \(J_1^i\otimes J_2^{r-i}\). Use vector-space bases adapted to both filtrations. Thus each local matched block has each radical-power rank tied. The same unit-minor argument gives saturated radical powers and free graded pieces with exact fibers.

For a graded local algebra let \(X\) be the closed subscheme of \(\mathbf P(J/J^2)\) cut out by the coefficients of \(u^2=0\) in \(J^2/J^3\). For two graded factors the degree-one space is their direct sum; the cross term of \(u^2\) is \(2u_1\otimes u_2\) in a separate bidegree of degree two. Therefore the projective scheme of the tensor product is \(X_1\sqcup X_2\), also scheme-theoretically. On a chart where a coordinate of \(u_1\) is nonzero, the cross equations kill every coordinate of \(u_2\), and the remaining equations are exactly those for \(X_1\); the complementary charts give \(X_2\). This handles nonreduced return schemes. Use the disjoint union of these projective schemes across the matched local blocks of (1). Its generic and special schemes are respectively
\[
                        m c\,X(A)\ \sqcup\ T,\qquad
                        m c\,X(B)\ \sqcup\ T,                       \tag{2}
\]
where \(c\ge1\) is the local-block count of \(C\), and \(T\) is the same disjoint union of all square-zero schemes of the returns' local blocks.

## 2. Cancel even arbitrary projective return components

Each \(X(A_P)\) is a smooth complete intersection of two quadrics in \(\mathbf P^{n-1}\), with its natural embedding. Indeed the equations are \(\sum a_i x_i^2=\sum b_i x_i^2=0\). At a projective solution, dependence of the two gradients requires every nonzero \(x_i\) to have its point \(P_i\) in the same projective line kernel in \(K^2\). Distinctness allows only one such index, which cannot solve both quadrics. The complete intersection has positive dimension for \(n\ge4\); its Koszul resolution gives \(H^0(\mathcal O_X)=K\) and no linear equations. It is geometrically connected, irreducible, and spans \(\mathbf P^{n-1}\). The embedded Hilbert polynomial depends only on \(n\).

Take the scheme-theoretic closure of the entire generic scheme of (2) inside the relative projective family (kill the parameter-torsion ideal in the structure sheaf). It is flat over the discrete valuation ring and its special fiber is a closed subscheme of the full special scheme. The latter has exactly the generic Hilbert polynomial, by (2). The homogeneous twisting bundle is relatively ample, even on the disjoint union. A proper closed subscheme would have a nonzero quotient-ideal sheaf with positive Hilbert polynomial for large degree. The flat closure therefore has the whole prescribed special scheme.

Every open-and-closed special component lifts to a clopen part of this proper flat family. Its \(0/1\) function lifts compatibly to all nilpotent parameter thickenings, which have the same topology, and then to a global idempotent by the theorem on formal functions over the complete base. Each part is flat and has nonempty generic fiber. The generic and special component counts in (2) agree, because \(X(A),X(B)\) are connected and \(T\) is fixed. Their connected components thus match one-to-one. This argument uses the full scheme; counting only top cycles would not bound what can specialize inside a higher-dimensional return component.

For any matched component the projective span cannot increase. Saturate the generic linear span in the free projective coordinate module; the flat generic closure is contained in the resulting projective subbundle, also at specialization. Give the identical components of \(T\) their original labels on both sides. A matching chain starting at a main \(X(A)\) and following repeated return labels ends at \(X(B)\): entering a cycle would require an extra incoming edge. The endpoints have the same projective span dimension \(n-1\), so every span along this chain has that dimension. Each matched family is therefore a genuine projective degeneration in that fixed dimension, by trivializing the saturated span. Projective orbit closure is transitive. We obtain a projective degeneration \(X(A)\rightsquigarrow X(B)\), with no projective return left.

## 3. The four-root invariant and exact native smoothing

The two-dimensional ideal space of quadrics in the last comparison specializes to the exact ideal space of the target: saturate the generic two-plane in the quadratic forms, then use vanishing on the flat family and equality of dimensions. The determinant binary form of any regular basis is primitive and specializes to the product of the \(n\) distinct linear factors of the target pencil. Generically its projective root configuration is \(P\), up to a fixed duality and a moving projective change of variables in the pencil. Give the latter a primitive two-by-two matrix over the valuation ring. If its reduction had rank one, all but at most one fixed source root would specialize to the same point. Normalized linear factors really record the roots of the special determinant: their primitive product has nonzero reduction, and the scalar comparing that product to the determinant is a unit. The special roots are all distinct, so the two-by-two matrix reduces invertibly. This proves projective equivalence of the two configurations. Conversely a projective equivalence gives a permutation and diagonal rescalings of the \(x_i\), taking square roots of the nonzero scalars over the algebraic closure, and hence an algebra isomorphism there.

For \(n=4\), the points \(\infty,0,1,\lambda\) have six possible cross ratios under reordering. Distinct orbits give incomparable multiplication tensors at fixed format \(7^3\). For real rational parameters \(\lambda>2\), no two distinct such parameters are in the same orbit.

Here is a separate exact smoothing over any commutative coefficient ring with specified \(a_i,b_i\), independent of the odd-characteristic lower proof. In a split algebra of \(n+3\) orthogonal idempotents \(e_i,f_0,f_z,f_w\), set \(z=t^3f_z\), \(w=t^3f_w\), \(1=\sum e_i+f_0+f_z+f_w\), and \(x_i=t e_i-t^{-1}(a_i z+b_i w)\). This is an integral basis change after inverting \(t\), and its products are regular:
\[
\begin{aligned}
x_i x_j &= \delta_{ij}(t x_i+a_i z+b_i w)+t(a_i a_j z+b_i b_j w),\\
x_i z&=-t^2 a_i z,\quad x_i w=-t^2 b_i w,\quad
z^2=t^3z,\quad w^2=t^3w,\quad zw=0 .
\end{aligned}
\]
Specialization gives \(A_P\); flattening gives the matching border-rank lower. In the tensor chart the inputs have nonnegative powers, and the inverse output map has pole at most three. Clearing the output gives an integer polynomial order-three chart for integral parameters (and the same native bound over arbitrary rings). This does not claim optimal order.

## Prior work and replay

[Krishna, On the Codimension-1 PGL4 Orbit Closures, arXiv:2603.28619](https://arxiv.org/abs/2603.28619) treats the uncatalyzed pencil orbits and their quartic invariant. [Gałązka–Keneshlou–Šivic, arXiv:2512.09428](https://arxiv.org/abs/2512.09428) recalls smoothability for Hilbert function \((1,n,2)\); that smoothability is not a novelty claim. We also compared [Koncki–Rimányi, arXiv:2607.16022](https://arxiv.org/abs/2607.16022), recent [Ganz smoothability](https://hexagonmath.org/2612.05056v1), and the [formal-functions theorem](https://stacks.math.columbia.edu/tag/02OC). Targeted 2025–26 arXiv/GitHub searches before proof and recheck did not find the arbitrary-catalyst transfer through an exact flat projective square-zero scheme or the resulting fixed-format continuous antichain. No ordinary dense square scalar-rank or exponent claim is made.

Run `bash replay.sh` (standard-library Python 3). The verifier checks the integer smoothing, projective parameter fixtures, and the finite linear algebra used to test the matching rules.
