# D795 — Entire Brent tangent space of all Strassen powers

**Theorem.** For the exact standard Strassen decomposition raised to its L-th Kronecker power, (N=2^L,r=7^L), the rank of the full ordinary Brent-equation Jacobian in its (3N²r=3\cdot28^L) displayed entries is
```
3·28^L − 3·10^L + 7^L
```
over **every field**. After removing the two trivial factor-rescaling directions per atom, the nullity is (3(10^L−7^L)); the subspace induced by global physical gauges has dimension (3(4^L−1)). Every remaining tangent direction is in the **linear span of derivatives of exact rational conditional-gauge curves**, not just a numerical slack direction. It does *not* follow that every sum of such directions integrates, that the local component dimension equals its tangent dimension, or that a decomposition with fewer products exists. At L=2 the ranks are 2101 and normalized nullity 153, with 108 beyond physical. At L=3 the same formulas give Jacobian rank 63,199 and normalized nullity 1,971.

The L=2 rank 2101 was already measured and published in [Vermeylen, Tensor Methods: Fast Matrix Multiplication and Rank Adaptation, 2024, Table 4.1](https://lirias.kuleuven.be/retrieve/a5e77aaa-c639-4f2a-a87e-144df5457236). [Li–Bao–Zhang, arXiv:2303.09754](https://arxiv.org/abs/2303.09754) study Brent Jacobians and local dimension bounds; [Li–Wang–Hu, arXiv:2607.15069](https://arxiv.org/abs/2607.15069) compare isotropy vs ambient tangent and construct inequivalent rational charts for other decompositions. Our claim is the exact all-power formula and structural span by conditional curves for this seed, not first computing the L=2 number or first non-isotopic rational families.

## 1. One-digit derivative arrangement

In one digit let (E=A⊗B⊗C) be the 64-dimensional coefficient tensor space, each leg dim 4. The three mode derivative images are (X_A=A⊗\operatorname{span}_i (b_i⊗c_i)) and cyclic variants, in the same ambient E. For the standard seven-atom representative with cyclic coefficient C the exact dimensions are
```
dim X_j =28 all j; dim(X_j∩X_k)=10 all j≠k;
dim(X_A∩X_B∩X_C)=7; dim(X_A+X_B+X_C)=61.
```
The replay builds the three full (64×28) integer matrices. It checks integral Smith diagonals: mode ranks 28; pair concatenations 46; total concatenation 61; and the stacked equality system (X_Au=X_Bv=X_Cw) rank 77 in 84 columns, hence triple dimension 7 since each mode map is injective. All nonzero Smith entries are units. These computations therefore certify the same ranks over every field, including F₂. The seven labeled atom tensors are independent (also certified with all unit Smith diagonal).

Let D be the span of these atoms, which is the common triple intersection. On a shared physical axis between two factor modes, an arbitrary matrix (H∈\mathfrak{gl}_2) gives the common derivative tensor
```
J_edge(H) = Σ_i (A_i H)⊗B_i⊗C_i = Σ_i A_i⊗(H B_i)⊗C_i
```
with corresponding cyclic versions. This is the derivative of the ordinary physical invariance, with the opposite signs on the two actual factor perturbations. Modulo D, the kernel of this map consists precisely of scalars: from pair-dyad independence of ({B_i⊗C_i}), membership in D implies each (A_iH) is proportional to (A_i); for the special (A_i=I) that forces H scalar. Thus quotient by scalars (not by trace, which would be unsafe in characteristic 2) gives three additional pair-intersection directions, exhausting dimension 10.

Choose complements of D in each pair intersection, and complements of the two incident pair spaces in each individual mode. The dimensions by membership mask are
```
ABC:7; each AB,AC,BC:3; each A,B,C:15; outside:3.
```
Indeed the chosen common and pair pieces are independent (a relation projected to the intersection with the third mode forces its pair complement term into D), and the combined proposed pieces span the actual sum with count (7+9+45=61). Thus they are direct and the last 3 complement E. The base derivative subspaces are literal coordinate sums in this adapted basis, not merely a numerical incidence table.

## 2. Tensorization gives exact ranks and all characteristic-safe dimensions

Reorder the three physical coefficient legs into L consecutive digits. For the product tape the derivative space in an individual leg is exactly (X_j^{\otimes L}), since both the basis directions of that whole leg and the other-factor pair directions tensorize, and each set of pair dyads is independent. A basis word of length L from the eight membership masks lies in (X_j^{\otimes L}) iff every digit's mask contains j. The three word spaces are coordinate spaces in one common basis, so inclusion–exclusion gives rank (3·28^L−3·10^L+7^L). The raw kernel subtracts this from (3·28^L), then removing the independent (2r) layer gauges subtracts (2·7^L). (This computation is about the unreduced equations retaining every coordinate; a sparsity-chart Jacobian would have different dimensions.)

For the physical group dimension after layer scaling, look at the special all-identity atom. It forces the three infinitesimal (G_j) to differ only by scalars if the induced projective tangent vanishes. For atoms with a single digit changed from this special, preserving rays then requires the common infinitesimal X to commute up to scalar with each corresponding local (2×2) rank-one matrix. Each relevant base rank-one physical matrix has nonzero trace ±1, hence is proportional to an idempotent P (the single-digit matrix tensored with identities is still idempotent in every characteristic). If ([X,P]=λP), multiply by P on both sides to get (0=λP), hence λ=0 even when the trace of the large projector vanishes in the field. The local base factors span M₂, so X commutes with the full local matrix algebras in each digit, hence with M_N and is scalar. The induced dimension is (3N²−3).

## 3. Exact curves spanning the normalized tangent

The kernel of the sum of three coordinate-space inclusions is generated by pair-sharing difference directions: for a basis word that lies in k of the three spaces, redundancy is a (k−1)-dimensional sum-zero space. A pair intersection at depth L is ((D⊕J_{edge}(\mathfrak{gl}_2/KI))^{\otimes L}). Consider one pure tensor in this expansion, determined by a choice of active digits S, a base atom label in each inactive digit, and a matrix H in each active digit. Look at exactly the fiber of the product decomposition whose inactive digit labels are fixed by those choices. Its sum is the inactive fixed atom factors times (T_2^{\otimes |S|}) in the active digits. Apply a physical gauge (I+t\bigotimes_{d∈S}H_d) on the shared active index only, throughout that fiber. Preserve all other fibers. On the active tensor the gauge exactly preserves the ordinary matrix multiplication identity; inverse matrices are rational in t and invertible around t=0. The derivative of the two adjacent factors has opposite signs and realizes exactly the pure pair-overlap word above. The empty active set corresponds to a trivial factor rescaling. These pure words span the Jacobian pair kernels, hence all tangent directions modulo trivial scaling are generated by such rational curves. Over a finite field this means rational/formal t-curves (not claims that enough nonzero parameters lie in the field, or about finite flip connectivity).

## 4. Stretched stationarity beyond physical gauges at the balanced center

For real (Phi=\sum_i\|A_i\|_F²\|B_i\|_F²\|C_i\|_F²) (the second-moment coefficient proxy in [Xie et al.](https://arxiv.org/html/2609.26077v1)), at the equilateral Strassen power every one of the conditional curves above starts with zero derivative of Φ. The varying fiber has its own balanced active power, so D794 gives its physical-orbit optimum along the arc, while inactive factor norms are fixed weights and other fibers unchanged. Since differentials are linear and the curves span the tangent, Φ is stationary on the **entire algebraic Brent tangent space**, not just on the gauge orbit. This does not prove a global or local minimum on the entire larger-format solution set.

An independent algebraic certificate from the replay: pull back the balanced Frobenius metric through the common one-digit P-gauge, so (|PAP^{-1}|_F²=\mathrm{tr}(A^T S A S^{-1})) for rational (S=P^TP). Solve the exact 84-equation system (J_1^TY=(1/2)\nabla\Phi) in the standard chart. The resulting rational normal covector Y ((3) free variables fixed to zero) is serialized. In depth L the tensor Y^⊗L is the needed half-gradient covector, since derivatives of an individual mode and Frobenius squared products factor under Kronecker product. The independent replay verifies all 2,352 coordinates at L=2 and directly eliminates the full 4,096×2,352 matrix modulo two, obtaining rank 2101.

Replay `verify_D795_Jacobian_and_conditional_gauges.py` SHA `788dcda958b10452f051cdafdcab20c7eb40745739c447793e5f4186ef603651`; JSON SHA `8227cf194fe3be05f28fc603f77d916941b96b8c2d0c50264e377a4a42b11be6`.
