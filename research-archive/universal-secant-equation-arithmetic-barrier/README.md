# Universal arithmetic lower bounds for secant equations

**Held candidate, verified over the complex field, pending independent build audit.**

Fix any rectangular three-mode tensor format a × b × c and integer r. A secant equation here is any nonzero polynomial P in the a b c entries that is zero at every sum of r pure tensors. It need not be homogeneous, minimal-degree, a generator of the ideal, or restricted to flattening methods.

For every straight-line rational arithmetic tape that computes P (arbitrary complex constants, free register reuse, all denominators formally nonzero on a nonempty domain), the following type-separated lower bounds hold simultaneously.

* If r ≥ 3 h², then h³ < 2 q + 1, where q is the number of nonscalar product or quotient gates, with all scalar-linear operations free.
* If r ≥ 1 + 3 h², then h³ < s, where s is the number of addition and subtraction gates, even when arbitrary products and divisions are completely free.

Thus each operation type independently requires Ω(r^(3/2)) operations. The exact integer bounds, not asymptotic assumptions, are Lean theorems. In the additive model binary addition/subtraction is counted, scalar scaling and constants are free. The tape uses a dependent register bank extended by one new register per gate, so it is a DAG straight-line program with unlimited sharing, not a formula or restricted-depth circuit. Scalar products can be written as free scaling; division by a nonzero scalar likewise. All nontrivial product/quotient gates are explicit. No comparisons or rounding are part of the model.

## Proof

The decisive projection theorem is stronger than projected Zariski density. If a linear map L from the tensor entry space onto a vector space of dimension at most h³ is surjective, there exists a linear subspace S consisting entirely of tensors of ordinary rank at most 3 h² such that L(S) is the whole target.

To prove this, choose a basis of columns of the map minimizing the sum of their distinct mixed-radix index weights. In that basis every earlier-weight column coefficient is zero at a later pivot, since otherwise exchanging that column lowers the basis weight while preserving invertibility. One mode has at least the cube root of the number of pivot coordinates as distinct mode indices. For this mode consider the fibers supported at each mode index with the other two factors fixed by a torus scaling t^(mixed radix weight). The normalized square minor on distinct pivot mode indices specializes to the identity at t=0, and hence is invertible for some t≠0. The entire span of these fiber tensors consists of pure tensors because both other factors are fixed. Greedily pass to quotient targets; when the remaining dimension is greater than h³ one more pure subspace reduces it by at least h+1. Summing the exact integer phase budgets proves the projection theorem.

For products and quotients, give each register its linear input part and set that part to zero after each counted nonlinear gate. Record the two linear input parts of its operands as constraints. Record one further constraint for the output. If two inputs differ by an element annihilated by these constraints, all nonlinear register values and all division-denominator validity conditions agree, and the final output agrees. The projection theorem matches every input to one of rank at most 3 h² with the same constraint values.

For additions, give the raw input registers coordinate log weights (linear forms), a scalar register weight zero, propagate addition/subtraction of weights under multiplication/division, and preserve the weight of the first operand under addition/subtraction. At each counted addition/subtraction record the difference of operand weights as one linear constraint. If a log-scaling direction d annihilates all these constraints, scaling the inputs coordinatewise by exp(d) scales each register by the exponential of its assigned log weight, including through divisions; validity is preserved.

Take a low-rank linear section of the constraint projection. Let R be the linear map that selects a point in this section with the same constraint values as the input direction z. Then every x(z) = (1 + Rz) pointwise-times exp(z − Rz) is a log-scaling of a tensor of rank at most 1+3 h². Its strict derivative at z=0 is the identity. The complex inverse function theorem shows these x(z) cover a neighborhood of the all-ones tensor. On valid inputs there the tape cannot return a nonzero value; incorporating the nonzero polynomial domain guard yields a polynomial that vanishes on an open neighborhood, hence is identically zero. The domain guard times P is nonzero, a contradiction.

## Lean verification

* Projection.lean: minimum-weight column basis, specialization of the normalized fiber determinant, rank reduction, and full projection_cover.
* Tape.lean: register DAG, gate-type counters, invariance of register values/validity, polynomial numerator-denominator pairs and exact division-domain guard, and mul_barrier.
* Barrier.lean: exponential local inverse, polynomial vanishing on a neighborhood, add_barrier, CP-sum equivalence, formal rational-output identity equivalence, and the direct final declarations universal_secant_mul_lower and universal_secant_add_lower.

The build uses the existing pinned SecantDegree Lean/Mathlib installation. Run ./build.sh with SECANT_LEAN_ROOT set to that package directory if not using the original local research layout. It compiles all three modules from source into a fresh private output directory, no reuse of earlier candidate oleans, and checks all seven printed axiom audits. Expected axiom list for each audited theorem: propext, Classical.choice, Quot.sound. No new axioms, sorry or admit.

The proof is formally verified over C. No claim of a bit-level, adaptive, floating point, finite-field functional, or actual matrix multiplication algorithm lower bound. For the ordinary matrix multiplication tensor format (n²)^3, taking r on the n^(9/4) scale makes the arithmetic lower bound on universal equations Ω(n^(27/8)), not a new lower bound on ω or on the tensor rank of matrix multiplication itself.

## Primary comparisons

The user's earlier theorem (pinned fa7992888 and Lean package 51cc4cfff) is a minimum-degree barrier; its README expressly distinguishes degree from evaluation time. The present result applies regardless of polynomial degree. Credit the classical additive-complexity normalization of Grigoriev–Risler and Rojas, *Additive Complexity and the Roots of Polynomials Over Number Fields and p-adic Fields* (arXiv:math/0201154v2, Definition 1); the log-weight proof here realizes that structure directly on a DAG rather than assuming syntactic normal form. Ganz, Hexagon 2612.05634v1 §§10.1.6–10.3, proves hard members in certain local ideal generating families, not lower bounds for every nonzero global secant equation. The latter paper explicitly distinguishes arbitrary radical equations and individual separators. ECCC 2026/138 rev.1, arXiv:2607.15848, §5 uses high-rank roots-of-unity hitting sets, not type-separated evaluation lower bounds for every secant equation. No equal-scope theorem identified in the focused authenticated-main and primary scan. The rank-method barrier literature concerns restricted methods rather than arbitrary rational circuits.
