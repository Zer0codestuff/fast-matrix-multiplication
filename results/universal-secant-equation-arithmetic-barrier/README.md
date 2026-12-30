# Universal arithmetic lower bounds for secant equations

Fix any rectangular three-mode tensor format $a \times b \times c$ and integer $r$. A secant equation here is any nonzero complex polynomial $P$ in the $a b c$ entries that vanishes at every sum of $r$ pure tensors. It need not be homogeneous, minimal-degree, a generator of the ideal, or restricted to flattening methods.

For every straight-line rational arithmetic tape (DAG with arbitrary complex constants, unlimited register reuse, and all denominators formally nonzero on a nonempty open domain) computing $P$, the following type-separated lower bounds hold simultaneously:

* If $r \ge 3 h^2$, then $h^3 < 2 q + 1$, where $q$ is the number of nonscalar multiplication or division gates, with all scalar-linear operations free.
* If $r \ge 1 + 3 h^2$, then $h^3 < s$, where $s$ is the number of binary addition and subtraction gates, even when arbitrary products and divisions are completely free.

Thus each operation type independently requires $\Omega(r^{3/2})$ operations, regardless of polynomial degree. Both exact integer bounds are 100% unconditionally formalized in Lean 4 + Mathlib in [formalization/secant-arithmetic](../../formalization/secant-arithmetic/README.md) with zero `sorry`s, zero external hypotheses, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Proof overview

The core geometric ingredient (`SecantArithmetic.projection_cover`) is stronger than projected Zariski density: if a linear map $L : \mathbb{C}^{a \times b \times c} \to V$ onto a complex vector space of dimension at most $h^3$ is surjective, there exists a linear subspace $S \subseteq \mathbb{C}^{a \times b \times c}$ consisting entirely of tensors of ordinary rank at most $3 h^2$ such that $L(S) = V$.

To prove this, choose a basis of columns of $L$ minimizing the sum of their distinct mixed-radix index weights; every earlier-weight column has coordinate zero at every later pivot. By pigeonhole, one mode has at least $\lceil m^{1/3} \rceil$ distinct mode indices among $m$ pivots. Fixing the other two modes by a torus scaling $t^{\text{weight}}$ yields a pure-tensor fiber subspace whose normalized square minor specializes to the identity at $t = 0$, hence is invertible for some $t \ne 0$. Passing greedily to quotient targets reduces the remaining dimension from $h^3$ to $0$ using at most $3 h^2$ pure-tensor subspaces.

- **Nonscalar multiplication/division barrier (`universal_secant_mul_lower`):** Track each register's linear input part, resetting it to zero after each counted nonlinear gate and recording the two operand linear parts (plus one constraint for the output). Any two inputs agreeing on these at most $2 q + 1$ linear constraints have identical register values, division validity, and output. Applying `projection_cover` matches every input to a tensor of rank at most $3 h^2$, forcing $P$ to vanish everywhere.
- **Additive barrier (`universal_secant_add_lower`):** Assign coordinate log-weights to raw inputs (weight $0$ for constants), propagate additive weights through products/divisions, and record one difference constraint per binary addition/subtraction. Any log-scaling direction $d$ annihilating all $s$ constraints scales each register by $\exp(w_i(d)) \ne 0$, preserving validity. Taking a low-rank linear section $R$ of the constraint map via `projection_cover`, the map $x(z) = (1 + R z) \odot \exp(z - R z)$ has identity Fréchet derivative at $z = 0$, hence covers an open neighborhood of the all-ones tensor by the complex inverse function theorem, while every $x(z)$ is a log-scaling of a tensor of rank at most $1 + 3 h^2$. Thus $P \cdot \mathrm{guard}$ vanishes on a neighborhood of $1$, contradicting $P \ne 0$ and $\mathrm{guard} \ne 0$.

## Scope and comparisons

- **Relation to degree barriers:** The repository's degree barriers ([universal-secant-equation-degree-barrier](../universal-secant-equation-degree-barrier/README.md), [cubic-secant-equation-threshold-and-directional-budgets](../cubic-secant-equation-threshold-and-directional-budgets/README.md)) bound polynomial degree rather than evaluation circuit size. The arithmetic barriers here apply to arbitrary polynomials of any degree.
- **Scope limits:** Over $\mathbb{C}^{d \times d \times d}$, $r = O(d^2)$ implies $r^{3/2} = O(d^3)$, which is linear in the ambient input size $N = d^3$; this is not an ambient-superlinear circuit lower bound, a bit-complexity bound, an adaptive rank-decision lower bound, or a lower bound on the tensor rank of matrix multiplication itself.
- **Prior work credited:** Additive-complexity log-weight normalization builds on Grigoriev-Risler and Rojas, *Additive Complexity and the Roots of Polynomials Over Number Fields and p-adic Fields* (`arXiv:math/0201154v2`, Def. 1), realized here directly on a general rational DAG without assuming syntactic normal form.

## Verification

Run:

```sh
bash replay.sh
```

This checks `SHA256SUMS` and executes `bash ../../formalization/secant-arithmetic/verify.sh` (`lake --wfail build` plus full transitive axiom audit in `Audit.lean`). See [AUDIT.md](AUDIT.md) for the statement and verification audit.
