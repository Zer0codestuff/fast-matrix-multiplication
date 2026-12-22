# F244 — Exact rank for all regular pencils with no base residue root (including noncyclic)

**Theorem.** Let (A,B) be an n×n×2 pencil over Z_p such that all p+1 nonzero projective residue slices are nonsingular. Choose any unit A, put (M=A^{-1}B), and let (b) be the number of its residue nonconstant invariant factors, equivalently the maximum eigenspace dimension over the algebraic closure of Fp. The exact rank over Fp, every Z/p^k, and Z_p is

    R = n + max(ceil(n/p), b).

No cyclicity of the residue or the characteristic-zero matrix is assumed. The construction is rational p-integral for rational p-integral input. The result is existential, not a lift of every given residue factor pattern. No claim concerns arbitrary higher-dimensional slice spaces or ordinary full MM rank. This extends F242 on a particularly important noncyclic region, including repeated small-field extension blocks.

## Lower bounds

The F242 projective decoder count now has no root contribution: each of the p+1 facets vanishes on at most s slots if r=n+s, giving n≤ps. For the other bound, any formula writes (xI-M=L D(x)R), where both L,R have rank n and D is diagonal. Choose a residue algebraic eigenvalue λ with eigenspace dimension b; it is outside Fp. Every nonzero decoder vanishes only at a base projective point, so (D(λ)) is invertible. The rank inequality for a product through r coordinates gives rank(λI−M)≥2n−r=n−s. Hence s≥b. Equivalently, on this no-base-root region the classic [Sumi–Miyazaki–Sakata field lower bound](https://arxiv.org/abs/0808.1167) has k=b. The proofs work for a finite field and pull back to every higher local level by reduction.

## Balanced short Krylov chains

Use residue rational canonical form to get a Krylov-chain basis with b generators and their invariant-factor lengths. Put (s=max(⌈n/p⌉,b)); if b<s, append zero-length chains. Any length list can be balanced by the following direct lemma, valid over any field:

Suppose a basis consists of powers of chosen generators, with two lengths L,d and L≥d+2. Let v be the long generator and w the short one. Shorten the long chain by deleting its last vector (M^{L-1}v), and start the short chain at (w'=w+c M^{L-d-1}v) with length d+1. For the first d terms the added long-chain contributions are all among the retained vectors, so these lower terms do not affect linear independence. The new last term is (M^d w+c M^{L-1}v); in the old basis its missing last-coordinate coefficient is a+c for some a. Choose c avoiding −a. If d=0 take (w=0) and c=1, giving exactly the removed vector. Thus every balancing step preserves a basis. Repeat until lengths differ by at most one (the sum of their squares strictly drops each time). All resulting lengths are ≤ceil(n/s)≤p. This is a short direct version of the balanced Krylov profile fact; see also [Aggarwal–Ram, arXiv:2105.15155](https://arxiv.org/abs/2105.15155) for the splitting-subspace context.

Lift each residue generator to Z_p. Its prescribed powers under the actual M form a unit Krylov basis because they reduce to the balanced residue basis. In that basis the nonfinal columns of each chain are just shifts staying in the chain, regardless of elevated-precision couplings and whether the invariant factors merge over Qp. Replace each of the s final columns by the final column of a split companion on its own chain, using distinct ordinary residue tags in that chain. The resulting block diagonal matrix is diagonalizable over Z_p by unit Vandermonde matrices. The difference is supported on s individual columns, hence is the sum of at most s explicit dyads. Conjugate back to obtain the exact rank upper bound. No lifting of residue invariant-factor **blocks** was used, only an invertible chain basis. It is the same proof at all levels of the local ring.

## Wider upper bound, with limitation

The construction proves (R_{Z_p}(I,M)≤n+max(⌈n/p⌉,b)) for any residue operator, even if it has base roots. But then the projective lower count subtracts the total geometric nullity at residue roots, and the Sylvester lower above only counts eigenspaces of nonbase roots. Thus the general finite-field rank need not equal this upper. F242 handles the full cyclic case more sharply by interpolating at repeated tags. No blanket equality for noncyclic base-root operators is asserted. No publication.

## Independent replay

`f244-replay/check_f244.py` starts with four noncyclic modal examples at p=2,3,5, including two copies of the same cubic over F2. It mixes the coordinates, performs all residue chain-balancing steps, independently perturbs higher digits of the true matrix, reconstructs the rational unit-pivot chain basis, and checks that only the claimed final columns differ from the split companions. All 476 change-of-basis coefficients and the unit Vandermonde tests pass. Resulting ranks are 9, 18, 14, 18 for sizes 6, 12, 10, 14, respectively.
