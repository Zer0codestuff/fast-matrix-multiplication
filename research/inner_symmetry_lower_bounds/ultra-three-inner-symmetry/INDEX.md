# Matrix multiplication with symmetry on the shared index

**Main result:** [a classification at all prime-power sizes in every field](field-dichotomy.md).
For n=p^a, among exact n×n algorithms admitting *some transitive group*
of permutations of their n shared coordinates, the exponent is exactly
3 in characteristic p and 1/2+ω_K(1,1/2,1) in every other characteristic.
In characteristic p the finite minimum is exactly n³. This is a result
about symmetry-constrained rank, **not** unrestricted ω or a 312-product
algorithm for 7×7×9. Literature priority is not claimed.

**Three independent vertex actions:** [three-index.md](three-index.md) gives exact Fourier-block additivity and the regular affine optimum. [nonsplit.md](nonsplit.md) proves that the same six-by-six S3³ symmetry requires 216 products over Q, R and F2, but 208 over C and F4. The F4 certificate verifies every coefficient and all 216 independent group actions. [graph-tensors.md](graph-tensors.md) extends the abelian charging argument to loopless graph tensors.

**Common diagonal conjugation:** [same-phase.md](same-phase.md) gives exact minimum rank over partitions into independently phased blocks for every cyclic modulus ≥7, together with the sharp exponent tradeoff max(ω,2+β) if there are n^β blocks. It also applies to fixed-length cyclic trace tensors. [low-phase.md](low-phase.md) proves leading cubic constant one already at prime phase orders three and five.

**Unipotent symmetry:** [transvections.md](transvections.md) proves that a single finite-field transvection family can forbid every weighted-invariant algorithm, even in the border. In characteristic two its exact projective-only minimum for shared dimension two is qmc, attained by explicit distinct active factors. It also treats simultaneous conjugation.

**Full shared-index linear group:** [full-linear.md](full-linear.md) gives exact exponential projective rank over every native finite field, as well as a sharp quadratic-field-extension gap in dimension two. The active support constructions use nonzero weights on every orbit line; no weighted-invariance assumption is made.

**Three full independent linear groups:** [independent-linear.md](independent-linear.md) gives the exact native-field rank at every square size. At size two in odd characteristic one orbit beats the product of the three one-index optima, with an explicit 576-product F3 witness.

**One full common conjugation group:** [common-linear.md](common-linear.md) gives the sharp exponential rate log_q(rank)=4n+O(1) over every native F_q with q≥3. It constructs reduced active weights in the original field and separates this action from the 6n+O(1) exponent of three independent groups.

**Two tied frames and one independent frame:** [hybrid-linear.md](hybrid-linear.md) gives the exact native-field rank for ordinary n×n×k multiplication with n≥9 under this intermediate action. Its tied evaluation factor changes when the characteristic divides n+1, in contrast to the n-divisibility test on a fully independent axis.

**Inverse-transpose synchronization:** [contragredient.md](contragredient.md) ties the same two frame spaces via dual actions and changes the native-field exponent to 6n in odd characteristic versus 5n in characteristic two. The explicit F4 evaluation certificate has 225 active terms.

**Complete signed-frame spectrum:** [signed-frames.md](signed-frames.md) summarizes all partitions of the three vertex GL groups with direct or inverse-transpose ties. The final mixed-sign all-tied case again has sharp base-q exponent 4n.

**Arbitrary shared-index incidence groups:** [poset-linear.md](poset-linear.md) gives the sharp exponential rate from weighted comparability, exact scalar rank for the full flag, and complete native-binary feasibility for any poset of blocks.

**One common triangular flag:** [borel-cycle.md](borel-cycle.md) gives sharp native rate q^(3n) for square matrix multiplication, with joint shear lower and a full active-support construction. All fixed ordinary trace cycles of length k have rate q^(kn), with a native-binary obstruction and a coefficient-extension contrast.

**Three independent triangular flags:** [borel-triangle.md](borel-triangle.md) proves the sharp rectangular rate log_q(rank)=m+n+c+O(log(mnc)) for native q≥3. A one-orbit unitriangular stabilizer bound supplies the lower rate.

**Proof order**
1. [One cyclic shift](README.md) already forces the full naive count in
   every characteristic, including the border closure. [Bundle rigidity](bundles.md)
   weakens term permutations to stable first-input subspaces at fixed outputs.
2. [Transitive groups in characteristic zero](transitive.md) give the global
   liminf exponent 1/2+ω(1,1/2,1) and global limsup 3. [Rational descent](rational.md)
   explains why this also holds over Q.
3. [Defining characteristic](modular-transitivity.md) treats all transitive
   actions at p-power sizes and gives the finite 30-versus-32 example.
4. [Truncated-polynomial groups](prime-powers.md) match the universal lower
   bound, within polylog factors, at **every** fixed-prime-power size.
   [The final field dichotomy](field-dichotomy.md) deals with arbitrary
   base fields, even when the degree of the auxiliary extension is zero
   as a field element. A matching global liminf theorem for unrestricted
   degrees in all positive characteristics is **not** claimed in the projective model. [literal.md](literal.md) handles globally preserved weighted terms.

**Orbit-count tradeoff:** [orbit-spectrum.md](orbit-spectrum.md) proves the exponent with up to n^β orbits for 0<β≤1. Only O(log n) orbits suffice for a subcubic algorithm at every integer size. [Optimizer consequences](optimizers.md) bound the largest orbit in any ordinary minimum-rank scheme.

**Examples**: [22 products for 2×6 by 6×2](affine6-factors.json), with an
S3 action on six coordinates; [45 for 2×12 by 12×2](affine12-factors.json),
with AGL(1,4) and denominator four; [30 for 2×8 by 8×2](dihedral8-factors.json),
with the order-eight dihedral group and denominator eight. These are
explicit positive symmetry contrasts, not unrestricted size records.

**Denominators and explicit group packings:** [valuations.md](valuations.md) proves r·ℓ^D≥mnp for rational transitive algorithms at n=ℓ^k. [semidirect.md](semidirect.md) gives an additive-character construction with a [436-product 4×32 by 32×4 example](truncated32-factors.json), checked on all 262,144 coefficients and all 32 group elements.

**Mixed degrees in defining characteristic:** [normal-sylow.md](normal-sylow.md) classifies the optimum exponent when the transitive group has a normal Sylow subgroup for the field characteristic. A fixed S3-regular action permits [22 products over F4](modular6-factors.json) but forces 24 in characteristic three.

**Local rank-313 application:** [companion.md](companion.md) and
[bundles.md](bundles.md) certify the stabilizer and displacement statements
for the exact ternary 7×7×9 scheme. Only those two replay scripts need
the neighboring astra-A ternary input; its digest is verified before use.
The other examples and tests are self-contained.

**Reproduce:** run `python3 -B check_all.py` from this folder. The runner
checks every manifest hash and reconstructs every stored audit and positive
factor file with standard-library Python. The finite computations exercise
specific examples and edge cases; proofs, rather than finite enumeration,
establish the general statements.
