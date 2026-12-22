# Independent C audit of B's Koszul lower bound for output masks

**Pass for ordinary and border rank.** For any nonempty selected-output
graph with e edges and largest column degree Δ, data width w, B's
Koszul argument implies
$$
     R,\ \underline R \ \ge\ e+\lceil e(w-1)/\Delta\rceil.
$$
For border rank take the Zariski closure over an algebraic closure;
the ordinary inequality works over any original field since extending
scalars cannot increase rank. Over the affine mask this specializes to
$Q^3+Q^2(w-1)$. No claim of tightness.

Audit, restated from B's checkpoint independently. Set
$a=\Delta+w-1$. Over an infinite extension choose distinct labels
$z_1,\ldots,z_a$ and one distinct $c_i$ for each physical row, none
equal to any z. Project the first tensor leg's original coordinate
$(i,\ell)$ to $\sum_t z_t^\ell/(z_t-c_i)e_t$, with $\ell=0,\ldots,w-1$.
For a fixed column j, the other input vectors
$B_j(z_t)=(1,z_t,\ldots,z_t^{w-1})$ in its local w-dimensional block
are Vandermonde vectors, and the output coefficient at neighbor i is
$1/(z_t-c_i)$.

Take the exterior map with domain
$\Lambda^{w-1}F^a\otimes C^*$ and codomain $\Lambda^w F^a\otimes B$.
Each column j gives its own direct block, since the incident edge
output coordinates and local input coordinates are disjoint between
different columns. At a fixed wedge T of size w in that block, the
kernel equation is a combination of the w independent $B_j(z_t)$
with $t\in T$. Each scalar coefficient must vanish. Fix a domain
wedge S of size w−1. By choosing all $T=S\cup\{t\}$, t outside S,
we find that $\sum_{i\sim j} u_{S,i}/(z_t-c_i)=0$ at Δ distinct t.
Clearing denominators gives a polynomial of degree at most
$\deg(j)-1<\Delta$ with at least Δ roots, hence zero. Its residues at
the distinct poles force all $u_{S,i}=0$. This proves injectivity
even in small characteristic (distinct labels exist after extension).
Signs from the exterior ordering are irrelevant to the Vandermonde
coefficient separation.

Thus the flattening rank is $e\binom a{w-1}$. On one dyad the
exterior factor is wedge by a vector with rank at most
$\binom{a-1}{w-1}$. Dividing yields the unrounded lower
$e\,a/(a-w+1)=e(1+(w-1)/\Delta)$. The same lower follows for
border rank because the rank upper condition for a fixed linear
flattening is Zariski closed. The case w=1 is just output flattening.
Zero-degree columns do not enter either direct decomposition.

Independent replay: `PYTHONDONTWRITEBYTECODE=1 python3
fmm_C914_mask_koszul_independent.py`. It builds the entire local
block map directly from wedge signs and modular rational
evaluations. Exact Gaussian rank passes all 288 unbalanced blocks
(16,017 total domain columns across cases) over three primes
and the complete affine $Q=2,3,5,7$ fixtures at width three.
The graph labels for a fixture need not equal the matrix
coefficient field. No input from B's verifier is imported.
