# Positive-semidefinite shared matching tapes have a divergent growth tax

Local architecture theorem, stronger than the global mask growth bound in this restricted matching model. Work over R. A tape on k matched outputs of width w≥2 may use one private product per output, d shared rank-one products, and arbitrary correction products that contribute **only across different positions** (none contributes to any matched diagonal block). Allow arbitrary real lane factors and weights/coordinates, subject to the following positivity:

* At position j a shared product g has diagonal w×w matrix `x_{g,j} x_{g,j}^T` PSD, allowing the two physical arms to be arbitrary elsewhere (any rank-one PSD diagonal block has this form, with zero permitted).
* It enters each output i with nonnegative coefficient α_{ig}. The private product can have either sign (absorb it into one of its two factors) and enters only its own output. No restrictions on its off-target factors.

Let G_i^priv be the absolute coefficient growth of the one private product for output i: its absolute output coefficient (absorbed here) times the two ℓ₁ factor norms. Then

    (1/k) Σ_i G_i^priv ≥ (w−1)² [k(w−1)/d − 1]_+².            (1)

In particular no sign/scale tuning **within this PSD shared class** can keep private growth bounded at fixed w while shared overhead d/k→0. For C892 signed group tapes this gives an intrinsic polynomial blowup in k/d under arbitrary positive rescaling and even arbitrary PSD shared pivots, not just for a choice of uniform ±1 coefficients. This is not a barrier for signed helper-decoder weights, non-PSD diagonal gates, extra private products, or unrestricted multiplication/rank and is not actual roundoff. Cross correction products only add to absolute growth if evaluating the tape expression without re-synthesis.

## Proof

Write `S_{ij}=Σ_g α_{ig} x_{g,j} x_{g,j}^T` for the shared diagonal block at position j in output i, and `s_{ij}=tr(S_{ij})≥0`. For j≠i the private diagonal block must cancel S_{ij} exactly, so if its factors there are u_{ij},v_{ij}, then `u_{ij} v_{ij}^T=−S_{ij}`. Hence `||u_{ij}||₁ ||v_{ij}||₁ ≥ |tr(u_{ij}v_{ij}^T)| = s_{ij}`. (In fact this S block must have rank at most one; we only use its trace.) For fixed i, Cauchy applied across positions gives

    G_i^priv = (Σ_j ||u_{ij}||₁)(Σ_j ||v_{ij}||₁)
              ≥ (Σ_{j≠i} sqrt(s_{ij}))².                      (2)

At the own position, `I_w=S_{ii}+u_{ii} v_{ii}^T`. Since the difference I−S is rank ≤1 and symmetric, choose a (w−1)-dimensional eigenspace W_i on which S_{ii}=I. Projecting each shared vector at position i onto W_i yields a Parseval frame there: with `v_{ig}=||P_{W_i}x_{g,i}||²`, `Σ_g α_{ig}v_{ig}=w−1`, and each `α_{ig}v_{ig}≤1` since the corresponding rank-one PSD matrix lies below the identity on W_i. Define

    t_{ig}=sqrt(α_{ig}v_{ig}/(w−1)).

Thus t_i is nonnegative, has Euclidean norm one, and has coordinate maximum ≤1/√(w−1); therefore `||t_i||₁≥√(w−1)`.

Use the projections only as a **lower** bound on shared traces across positions: `s_{ij}≥Σ_g α_{ig} v_{jg}`. Cauchy in g yields

    sqrt(s_{ij} s_{ji}) ≥ Σ_g sqrt(α_{ig} v_{jg} α_{jg} v_{ig})
                       = (w−1) 〈t_i,t_j〉.

Crucially for i≠j the support overlap J_{ij}={g:t_{ig} t_{jg}>0} consists of gates with α_{ig}>0 and nonzero projected x_{g,j}. All these x_{g,j} must be collinear since S_{ij} is a sum of PSD dyads of rank ≤1. Their projections to W_j are still collinear. Their contributions to the **own** Parseval frame at j therefore satisfy `Σ_{g∈J_{ij}} α_{jg}v_{jg}≤1`: a positive sub-sum below I supported on one line has trace ≤1. Interchanging i,j gives the same restriction at i. By Cauchy on the overlap, `〈t_i,t_j〉≤1/(w−1)`. It follows that

    sqrt(s_{ij})+sqrt(s_{ji})
       ≥ 2 sqrt((w−1) 〈t_i,t_j〉) ≥ 2(w−1) 〈t_i,t_j〉.

Summing over distinct pairs and using Cauchy for the d nonnegative coordinates of Σ_i t_i gives

    Σ_{i≠j} sqrt(s_{ij})
       ≥ (w−1) (||Σ_i t_i||²−k)
       ≥ (w−1) (k²(w−1)/d − k).

Combine the nonnegative part of this bound with (2) and Cauchy over k outputs. In fact (2) can add `sqrt(|tr(u_{ii}v_{ii}^T)|)` inside its parenthesis, so if every private own diagonal block has trace of magnitude one, (1) improves to `[1+(w−1)(k(w−1)/d−1)_+]²`. No assumption of identical diagonal supports or normalized term weights is used; for negative α cancellation between shared gates could invalidate the key trace domination, so that scope restriction is material.

## Checks and scope

For standard signed groups with constant group size L, a width w group design needs d=k(w−1)/L shared gates. This gives `(w−1)²(L−1)²` as the unconditional private average lower versus exact signed private growth `[1+(w−1)(L−1)]²`. With the one-unit own trace the lower is attained by these standard signed groups, all with equal in-group scales. The general positivity proof does not merely count nonzero coefficients; it controls actual numerical magnitudes. At w=2 with a single shared product over k matched positions and one private product/output, the lower is (k−1)² (standard expression has k²), so the asymptotic order is already sharp for that isolated tape. Neither conclusion rules out optimizing real coefficients in non-PSD mixed tapes; the intrinsic harmonic result in `MASKED-BILINEAR-ENTRYWISE-GROWTH-HARMONIC-LIMIT.md` remains the architecture-independent bound on their whole decompositions when actual crossing-bank products are included. This note intentionally does not extrapolate its stronger restricted growth to general algorithms.
