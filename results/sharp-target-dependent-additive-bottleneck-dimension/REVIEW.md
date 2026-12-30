# Release review

Conservative importance: **8/10, continuous architecture theory**.

A target-specific additive two-block representation rho(A(x)+B(t)),
where A is allowed to be fully joint on d variables, has exact
universal scalar dimension d+1. A fixed explicit [0,1]-valued target
forces an actual 0-versus-1 encoder collision for every dimension
M<=d, attaining the maximal possible uniform error 1/2. This
settles the indexed scalar one-ary pooling dimension n, including
the critical n-1 case. It does not settle the full all-layer minimum
width of a deep KAN, higher arity, vector-block pooling or practical
architecture speed.

Direct Syed–Nambiar–Siegel arXiv:2605.08377v1
(https://arxiv.org/html/2605.08377v1), Definition 2 and Theorem 1
give the target-dependent indexed architectures and d(n-1) lower
bound at k=1 (n-1 for scalar elements). Their shared-to-indexed
reduction has only the direction explicitly credited in the proof.
Wagstaff et al. JMLR 2022 already obtain the maximal-gap threshold in
the shared symmetric scalar model; it does not imply the
independently indexed or arbitrary joint-block model. Buck's scalar
nomographic obstruction and KST separable-outer theorem and Ismailov
2026 edge alphabet are distinct and credited. Current direct targeted
searches did not find the full indexed/joint two-block result.

Independent proof checked compact disjoint saturation-face images,
continuous separating coordinate decoder, piecewise-affine
approximation and degree-one straight homotopy, the finite
affine orientation decomposition into actual nonzero-degree
A-preimages in the central plateau, and the path and entire
translate trapped in a bounded nonzero-degree component. A compact
set cannot contain a nonzero translate of itself, yielding the
literal separated collision. No injectivity of A or fixed encoder
assumption is needed. The dimension-M padding and maximal error
upper and lower are exact.

Source SHA256SUMS a4481bf27b938e62d9542dbf33fd3bcbd0bbc6b456e15fbcdc492171c1892d92,
all SHA and independent default Python BYTE_IDENTICAL. 237,042
finite exact rational controls, including actual scalar, planar,
and higher-dimensional encoder collisions; not a numerical
performance test. No actual training, compression or GPU/LLM
speed claim.
