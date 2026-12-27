# Spectral approximation from entries: deterministic and randomized adaptivity frontiers

This collection addresses two explicit open questions in Bhattacharjee, Dexter, Musco, Ray, Sachdeva and Woodruff, *Universal Matrix Sparsifiers and Fast Deterministic Algorithms for Linear Algebra* ([ITCS 2024](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.13/LIPIcs.ITCS.2024.13.pdf), [arXiv:2305.05826v3](https://arxiv.org/html/2305.05826v3)). It supplies exact, logarithm-free deterministic query frontiers and the randomized information frontiers for general bounded matrices. This is numerical linear algebra in an exact physical ENTRY-query model, not an arithmetic-complexity improvement for ordinary matrix multiplication. A separate actual low-rank reconstruction algorithm below also closes the computational-decoder gap for the new adaptive query model.

## Main results

For arbitrary n×n real symmetric or complex Hermitian PSD input with diagonal entries at most one, the desired additive spectral error is εn. Deterministic adaptive approximation previously had an open gap to the randomized O~(n/ε) bound. The exact answers are now:

| Access model | Required actual entry queries |
|---|---:|
| Deterministic adaptive, PSD-dominated rank O(1/ε) output | Θ(min(n²,n/ε)) |
| Deterministic nonadaptive, arbitrary output | Θ(min(n²,n/ε²)) |

The adaptive upper is an actual ridge-Nyström column bank; the nonadaptive lower applies even to positive definite rational correlation matrices with minimum eigenvalue ≥1/2 (n≥3), and even if only the top eigenvalue is estimated. This identifies a true adaptivity advantage rather than a sparse-output restriction.

For arbitrary real or complex m×n matrices A with |A_ij|≤1, m≤n, set H=√(mn) and require ||A−X||₂≤ε max(H,||A||_{S_p}), every real p≥1, 0<ε≤1/8. The complete hierarchy, up to absolute constants independent of p (and the one indicated logarithm), is:

| Access model | Entry queries |
|---|---:|
| Deterministic adaptive or nonadaptive | Θ(min(mn,n m^{2−2/p} ε^{−4/p})) |
| Randomized nonadaptive | Θ(min(mn,n/ε²)) |
| Randomized adaptive, 1≤p≤2 | Ω(min(mn,n/ε^p)); O(min(mn,n ε^{−p} log(100(m+n)(1+log(1/ε))))) |
| Randomized adaptive, p≥2 | Θ(min(mn,n/ε²)) |

For p≥2 the deterministic expression saturates mn. At p=1 and square dimension, the deterministic general result closes the open adaptive gap after Theorem 6 in arXiv §4.2 (Theorems 7/8 in the publication), improving the adaptive lower Ω(n/ε²) to Ω(min(n²,n/ε⁴)) and matching it with a logarithm-free actual sparse Hadamard mask. The lower works even for deterministic scalar singular-value estimates. Randomized lower bounds here concern approximate matrices/linear evaluations, not scalar norm-only estimation. Randomized success probability is .99 for every fixed input, not a simultaneous guarantee across all inputs.

## Computational adaptive reconstruction

A separate global-thinning, actual row/column-bank correction and spectral-shrinkage algorithm attains the randomized adaptive information bound up to logarithms, without unrestricted convex completion. For R=ceil(ε^{-p}), 1≤p≤2, and any admitted square multiplication exponent 2<ω'≤3, its actual arithmetic is
    O~(n R^{ω'−1} + min(R ε^{-2}, mn R^{ω'−2}))
    ≤ O~(n[R^{ω'−1}+ε^{-1}R^{(ω'−1)/2}]).
It returns rank O(R) actual factors except on the full-input branch, without knowing ||A||p. In particular for p=1 the arithmetic is O~(n ε^{−(ω'+1)/2}) and queries O~(n/ε), strictly improving the standard O~(n/ε²) randomized spectral mask arithmetic for the nuclear-normalized task when ω'<3. This uses the given multiplication exponent and Sobczyk's published Hermitian diagonalization primitive, not a new ordinary multiplication exponent or measured speedup. It does NOT claim this improvement for the stronger εH absolute error on arbitrary matrices.

## Proofs and mechanisms

- [PSD adaptive upper and lower](psd-adaptive/README.md): actual trace-augmented local ridge dictionaries, geometric merge/reduce costs and optimal deterministic physical-column Nyström.
- [PSD nonadaptive lower](psd-nonadaptive/README.md): indistinguishable rational correlation completions using positive and negative spectral parts; no sparse-output hypothesis.
- [General adaptive lower and completion upper](general-completion/README.md): actual zero-transcript least-probed-row construction and scalar Cauchy Fourier tent truncation. Completion is an allowed arbitrary output; the following stronger sparse proofs supersede the need for completion in the deterministic upper.
- [Square nuclear-normalized sparse mask](general-nuclear-weighted-mask/README.md): nonnegative weighted BSS graph masks and the Fourier estimate of the discarded tail; polynomial-time mask preparation, sparse output and linear-in-mask application.
- [All-p rectangular deterministic sparse masks](general-all-schatten-sparse/README.md): repeated simple regular graph masks with bounded entry weights, second Fourier estimate for entrywise squared tent, Schatten interpolation and matched rectangular lower. Mask precomputation is independent of A; finite search suffices, not asserted to be uniformly efficient.
- [Randomized adaptive and nonadaptive information frontiers](randomized-adaptive/README.md) and [geometric total-query budget](randomized-adaptive/BUDGET.md): self-normalizing residual estimates and norm-constrained bounded completion, independent latent-bit and rank-one hidden-support lower bounds. This adaptive decoder is an information result, not a near-query-time algorithm.
- [Computationally efficient adaptive reconstruction](randomized-adaptive-efficient/README.md): actual low-rank global sampling, cross covariance row/column banks, gap-free exact factor shrinkage and arithmetic cost. The information-only companion remains as the stronger explicit logarithmic query ledger.
- [Log-free randomized nonadaptive shared mask](randomized-nonadaptive-log-free/README.md): classical Le–Levina–Vershynin graph regularization, preissued independently of A, and layer-cake comparison for arbitrary complex bounded matrices. The classical concentration theorem is not a new result.

Strongest prior inputs are credited in each proof, including BSS graph sparsification, Cohen–Nelson–Woodruff covariance selection, Musco–Musco recursive Nyström, Zhu/Tikhomirov–Youssef regular graph spectral bounds and LLV regularization. No change to ordinary matrix multiplication exponent, native-word precision, measured hardware performance, or unqualified runtime improvement is claimed.

## Exact verification

Run bash replay_all.sh. It verifies all source SHA256 manifests and reproduces all nine JSON result streams byte-for-byte, using only Python's standard library. The fixtures check actual finite rational/algebraic certificates and physical-query ledger identities. They are not empirical substitutes for the analytical proofs and do not test large asymptotic runtime.
