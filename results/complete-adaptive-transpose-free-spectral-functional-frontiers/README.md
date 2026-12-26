# Complete adaptive transpose-free spectral functional frontiers

26 December 2026.

Three independently specified exact-real information-theoretic results develop a complete polynomial-order classification of arbitrary adaptive forward-only matrix queries for singular-value functionals. They answer several of the questions in [Halikias–Hochstenbach–Townsend, arXiv:2606.01335v1 §9](https://arxiv.org/html/2606.01335v1). No general scalar linear-sketch lower theorem is claimed anew, and no new ordinary matrix multiplication exponent, bit complexity or hardware speed is asserted.

## 1. Sharp all-shape operator norm and even Schatten powers

The [first theorem](operator-even-p-and-known-spectrum-obstructions/README.md) gives exact randomized adaptive query counts for an unknown real m×n matrix, r=min(m,n):

- Relative spectral norm (1±ε), small ε: Θ(min(n,m/ε²)).
- One-sided multiplicative factor [||A||,α||A||], α≥1+c₀: Θ(max(1,r/α⁴)). For the symmetric factor [||A||/β,β||A||], substitute α=β².
- Every fixed even p≥2, fixed sufficiently small positive relative error: Θ(max(1,r^(1−4/p))).

The proof reduces adaptive forward transcripts under right-invariant priors to a common kernel of canonical columns, with a precise conditional orthogonal stabilizer argument. It credits the strongest oblivious sketch lower of [Li–Woodruff, 2202.09797](https://arxiv.org/html/2202.09797) and exact covariance-moment upper of [Kong–Valiant, 1602.00061v5](https://arxiv.org/html/1602.00061v5). A different cross-Gram upper matches the entire growing-factor law. It also proves Ω(n) forward-query obstructions to spectral norm, complex numerical range, and resolvent norm at zero even on known-spectrum near-normal involutions A²=I with eigenbasis condition 1+O(γ), at accuracy cγ. Simple known spectrum/singular-value input classes give Ω(n) for approximate right singular direction, a null line and orthogonal least squares.

## 2. Unconditional non-even classification, even at arbitrarily slowly growing condition

The [second theorem](unconditional-noneven-and-conditioning/README.md) proves that for every fixed finite non-even p>0, every fixed nontrivial relative accuracy, forward-only estimation of Schatten p norm (quasi-norm when p<1) needs Ω(r/polylog(r)) queries, even full-rank known-spectrum real involutions with ordinary and eigenbasis condition polylog(r). The proof is elementary in its observation comparison: two truncated likelihoods of a hidden rank-one Gaussian covariance spike have overlap kernel (1−αβt²)^(-q/2); matched amplitude moments cancel the low terms, rare large overlaps are bounded **after** truncation, and a hybrid comparison after revealing other orthogonal axes transfers this to many eigenvalues. No general arbitrary-measurement theorem is needed.

This combines with part 1 to give the unconditional polynomial query exponent across **all** fixed positive Schatten exponents. Furthermore for ANY divergent condition ceiling κ(r), no matter how slowly, the non-even class already has r^(1−o(1)) worst-case forward query count, while each fixed condition ceiling permits a strictly sublinear polynomial exponent. This is a polynomial-order transition, not a sharp joint κ,ε,p rate.

The latest [Lin F. Yang, 2608.22247v3](https://arxiv.org/html/2608.22247v3) independently gives the stronger arbitrary oblivious linear measurement dimension lower and a polylog-saving upper for all non-even p, including the same scalar moment witness. We credit Appendix A.5 explicitly; our one-sided lower proof is independent of its particle path and tensor estimates. Its row-only upper for non-even p is also credited as a related upper, not proved here.

## 3. Complete polynomial approximation characterization of compact-interval spectral functionals

The [third theorem](polynomial-degree-complete-functional-characterization/README.md) considers ANY continuous scalar f on a fixed compact positive spectral interval I. Let E_j be best degree-j uniform polynomial approximation error (weighted relative error if f>0). If E_(D−1)>ε>E_D, then estimating the normalized trace of f(Σ) from independent Gaussian covariance samples needs and suffices

    Θ(max(1,d^(1−2/D)))

samples. The **same exact exponent** holds for arbitrary adaptive forward-only products estimating the normalized sum of f of the nonzero squared singular values of a matrix of known rank d, in the specified wide shapes (input dimension at least a sufficiently large fixed multiple of d, output dimension at least d). The upper holds for all shapes. Thus no full-rank square lower for arbitrary f is inferred from this restricted transfer; the separate homogeneous-power involution theorem above actually handles full-rank square inputs. For ε equal to a best-approximation error the strict adjacent bounds give a sandwich, and constant approximants are the zero-query case. Examples include inverse and fractional powers, normalized log determinant (additive), resolvent traces and arbitrary continuous spectral costs. Fixed-interval condition and tolerance are held fixed in this polynomial-exponent theorem.

The classical finite-dimensional best-approximation dual gives an EXACT equal-low-moment pair with separated functional values; the quantitative one-sided likelihood comparison yields the matching lower at the one missing moment. The upper uses only standard Gaussian cycle moments. This gives a precise characterization by a familiar scalar approximation quantity, rather than a heuristic polynomial upper alone.

## Reproduce

Run bash replay_all.sh. All three original finite rational checks and JSONs are preserved literally and independent checks reproduce every byte. They exercise explicit adaptive rotations, moment cancellations, spike cross-precision inverses, known involution embeddings, and primal/dual polynomial approximation identities. Finite checks supplement the proofs; they do not simulate Gaussian tails, validate a separate general sketch paper, or benchmark runtime. These are exact-real matrix-vector/sampling results, not a Gaussian sampling implementation or a statement about finite-bit hardware.
