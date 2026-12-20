# Type-conditioned exact cross-layer routing for P4 formulas

The previous explicit two- and three-layer certificates can be
strengthened by choosing short-centered path routings as a function
of the entire component-word type. This is an existence construction
with a completely specified finite atlas and rational algorithm for
the route, not a practical choice of macro depth. The method is a
matrix-multiplication application of finite spectral rebalancing:
see [Alman and Li, arXiv:2509.14489](https://arxiv.org/abs/2509.14489)
for neighboring duality results on depth-two circuits. The exact
physical packet restrictions, monic closure and adaptive all-aspect
analysis here are the additional steps.

## Exact policy construction

Fix a tested exponent e, with t=e/3 and alpha=(e-1)/2. Use four
price vectors H: volume (t,t,t), short face (e-2,1,1), and the
two directional moments with exponent 1 on respectively the
middle and longest axis and alpha on the other axes.

At each macro recursion choose A (all endpoints independently) or
the type-conditioned action B described here. Label the source
components by their center colors 0,1,2 plus a singleton type.
There are respectively c,c,c,r-12c copies. Only type 0 (short-centered
P4) has nontrivial choices; all other types take the endpoint
decomposition. The local menu contains endpoints, middle plus
two singleton products, and the explicit physical rectangle
partitions of two, three or four aligned short-centered paths
and their mirrors. All are defined by literal cell sets in the
local atlas and checked against the exact product support.
An action using g aligned paths has positive per-occurrence
price a_h=(sum_box product_i width_i^H_hi)^(1/g) on test h.

Fix a macro depth K and a component word of length K. If its
empirical proportions are p, route its type-0 occurrences using
a mixture q over the finite action menu. Allocate those occurrences
by a fixed ordering of layer positions, round down the requested
counts to multiples of each template's degree g, and put the
bounded remainder into endpoint matching. The choices use only
the type word, not any tail labels or input matrix data. Route
the other component occurrences independently. Distinct original
component words and template boxes give disjoint native word sets.
The physical restriction and central coefficient transport are
as in CORRELATED-P4-CROSS-THRESHOLD.md.

For types j with multiplicities m_j, write L_jh=log a_jh for the
independent endpoint rates, and L_0bh for a short-path action b.
Up to an additive fixed rounding constant in log price, the total
contribution of an empirical type p to test h has log divided by K
at most

    H(p) + sum_j p_j log m_j + sum_(j!=0) p_j L_jh
           + p_0 sum_b q_b L_0bh.

The entropy term is just the elementary upper bound on the number
of words of a given type. The q choice solves a finite minimax linear
problem over the four tests, with outward rational upper logs. It
can be computed exactly, because the entropy and multiplicity
terms are common to every test at this fixed p, so need not enter
the LP. All suffix choices and the rounding rule are deterministic.

## Dual exact certificate

Replace each L by a rational upper bound and denote it by the same
symbol below. For fixed p, finite linear minimax interchanges the
choice of q with the worst distribution y on the four tests.
Optimizing over all p uses the elementary entropy identity
max_p (H(p)+sum_j p_j v_j)=log(sum_j exp(v_j)).
Thus a uniform upper bound is log of the maximum on the simplex of

    F(y) = sum_(j!=0) m_j exp(sum_h y_h L_jh)
         + m_0 exp(min_b sum_h y_h L_0bh).

Subdivide the simplex by the rational hyperplanes where two action
scores in the minimum coincide. On each cell F is a sum of
exponentials of affine functions and therefore convex. Its maximum
is attained at a vertex. The verifier constructs the local boxes
exactly, forms outward interval logs, computes the rational cell
vertices, and bounds every exponential from above. It accepts
only if Fmax<s^e and the independent endpoint action A has strict
volume slack at that same e.

The number of empirical types is at most (K+1)^4. Rounding causes
a bounded multiplicative penalty (allow exp(64) for the recorded
small templates). A sufficient fixed macro depth is chosen to
satisfy

    exp(64) (K+1)^4 (Fmax/s^e)^K < 1/2.

Consequently B simultaneously strictly contracts the four required
price rows at this finite K. The constant-plus-two-tails potential
from CORRELATED-P4-CROSS-THRESHOLD.md then supplies the exact direct
square exponent e, with no aspect cap. This argument proves
existence of a generative macro implementation. It does not claim
the full tape was materialized or that its constants are useful
at practical dimensions.

## Verified numbers and limiting comparisons

| source | pure-P4 critical exponent (approx.) | 2/3 local atlas type-conditioned e |
|---|---:|---:|
| F91 rational 30, 11874 terms | 2.7550830070557 | 2.7550745 |
| Monic-seven 30, 11877 polynomial slots | 2.7551426372968 | 2.7551341 |
| Monic-seven 32, 14183 polynomial slots | 2.7551798927418 | 2.7551719 |

The table is certified in certify-type-spectral-final.jsonl. A
conservative sufficient macro depth is 536,870,912 in these
certificates; it is a fixed constant for asymptotics, not a practical
implementation parameter. The four-layer extension is recorded
separately where the exact vertex replay passed. Small explicit
options are independently available from the finite two-/three-layer
atlases.

The monic coordinates are valid: for each fixed pattern of lift
positions and fixed prefix boxes, all lower maps are literally the
same for every choice of original lift gate labels. Polynomial
cancellation is tensor linear on that entire cluster. The product
scale at a macro step is the Kth power of the original normalized
scale, so the two bases stay coprime. The monic coefficient simulation
adds polynomial-logarithmic overhead in n at each fixed macro size.
The joint two-source table therefore gives O(n^2.755172) arithmetic
over any associative unital ring, in this constructive routing
framework. This is not a new unrestricted exponent or finite-size
rank claim; explicitly exact tensor-power approaches outside this
routing model can do better asymptotically.

Replay from integral-lita:

    python3 -B p4-directional-cross/certify_type_spectral.py
    python3 -B p4-directional-cross/certify_spectral_four.py

No public release was performed.
