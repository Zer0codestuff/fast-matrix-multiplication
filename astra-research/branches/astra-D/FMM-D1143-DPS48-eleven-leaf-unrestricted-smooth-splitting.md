# D1143 — an unrestricted smooth-splitting radius of eleven native leaves

Over every characteristic-zero field, at *any* already-separated
D1046 state with seven terms per native leaf, select an arbitrary
packet supported on at most **eleven** of the 48 leaves, with any
number of products from each leaf. Its ordinary unrestricted ordered
Brent germ at that displayed decomposition is smooth and splits
into the corresponding individual-leaf partial germs. Thus this
covers packets of up to **77 products**, without requiring any mode
to have globally direct factor planes. The irreducible component
through the displayed point preserves every leaf subtotal, and no
product of that component can vanish at any finite point.

This is a local-component result, not a global refactor or rank
lower bound. It does not exclude jumping in one discrete move to
a different isolated component.

## A full first-order separation criterion

For leaf h let A_h,B_h,C_h be the 4-dimensional native planes
inside the physical spaces A,B,C. Put

    T_h = A⊗B_h⊗C_h + A_h⊗B⊗C_h + A_h⊗B_h⊗C .

Every first-order change of the subtotal of any selected partial
leaf lies in T_h. If the T_h form a direct sum over the selected
leaves, the zero derivative of the sum forces each subtotal
derivative to be zero separately. Quotient out any one native
factor plane to find that each individual changed factor stays in
its own plane: the unchanged opposite dyads within the leaf are
independent since they extend to a rank-minimal seven-term MM₂
formula. No leading-sector or matched-ray hypothesis on the selected
factors is needed.

Then the full tangent is the product of the intrinsic partial-leaf
tangents. D1126's de Groote/stabilizer argument makes each intrinsic
germ smooth in characteristic zero (with every exterior displayed
factor frozen). Their product realizes the entire tangent dimension
with an exact smooth family. The ambient germ is therefore also
smooth and its unique irreducible component is the closure of that
product of intrinsic germs. Leaf subtotals stay fixed on it by
polynomial identities. Replacing a term by zero on the component
would contradict rank minimality of that selected subtotal inside its
native leaf. This inference does not depend on global directness of
the original factor planes or their triple spans.

## Certifying direct tangent spaces by a small block-support code

D1121 decomposes each of A,B,C into four ambient 16-dimensional
eigenspaces over Q(zeta), with A_h,B_h,C_h projecting to the
direct sum of exactly one ray in each sector. In a triple of sectors
T_h is therefore the ordinary affine Segre tangent space at that
triple of native rays, of dimension 46:

    K^16⊗b_h⊗c_h  +  a_h⊗K^16⊗c_h  +  a_h⊗b_h⊗K^16 .

Use the full first summand basis and omit a nonzero pivot coordinate
in the varying factor in each of the second and third summands. This
gives 46 independent columns per leaf, over the residue field and
over the split characteristic-zero field. Indeed in each factor a
coordinate hyperplane complement to its native ray is a direct
complement. Total columns per triple-sector block: 48×46=2208.
The 4096 physical rows are indexed by the 16³ standard coordinates.

The D1121 exact lifted rays reduce at the prime above 2 to the
precise F₄ inputs, so independent columns on a specified subset
over F₄ imply independence over Q(zeta) and in characteristic zero
generally. Do not infer the converse. Compute the kernel over F₄
in each of the 64 blocks. A vector in that kernel has one 46-coordinate
block per leaf; we need every nonzero vector to occupy at least 12
blocks. The nullities are 0, 8, 16, 40, or 55.

The exact finite covering certificate works on a nonzero linear
subspace W of such a kernel. Any leaf whose coordinate map restricted
to W is injective contributes a compulsory occupied block for every
nonzero vector, say f such blocks. Zero maps contribute nothing.
If f>11, the branch is closed. Otherwise choose **any** 12−f distinct
remaining nonzero noninjective leaf maps. A vector of weight at most
eleven must vanish on at least one of these maps. Recurse on their
kernels inside W, which are strictly smaller-dimensional. If the
total number of nonzero maps were at most eleven, a nonzero vector
in W would itself be a counterexample and the checker would report
it. This does not occur. Sorting by descending map rank only makes
the exhaustive covering compact; it cannot change the logical
scope. Canonicalization memoizes exactly the same subspaces.

All 64 blocks pass: 16 trivial, 48 nontrivial. Thus no proposed
union of ≤11 leaves can have a nontrivial full-plane first-order
relation in *any* sector. The sum of the corresponding T_h is
direct over the algebraic closure, and descends. For caution the
checker actually detects weight 12 in 16 reduced blocks; this is
**not** a characteristic-zero counterexample without a lift, and
not a derivative of a real partial Strassen packet without a
second compatibility check across sectors. No larger radius is claimed.

## Replay and pins

    clang++ -O3 -std=c++20 scout_D1138_DPS48_sector_tangent_kernel.cpp -o scout_D1138_DPS48_sector_tangent_kernel.run
    ./scout_D1138_DPS48_sector_tangent_kernel.run D1121-exact-lift-sector-ray-mod4.in > D1138-sector-tangent-kernels.out
    clang++ -O3 -std=c++20 verify_D1143_DPS48_sector_tangent_minimum_support.cpp -o verify_D1143_DPS48_sector_tangent_minimum_support.run
    ./verify_D1143_DPS48_sector_tangent_minimum_support.run D1138-sector-tangent-kernels.out 11

Kernel source SHA256 `41872b75f3965ea02868f7ccaf1b46604fc58e8d04fee3cde0b2ecdc9a9d2ab7`;
kernel table `33f4738fe7d6d30a978d37271824bda4aa9b531c826764ae4b617e60eb1f99f8`;
cover checker `a370c2783f512ac97d7035570179b74fb7cfc0bd7c04d62561801564ba6e1e36`;
pass table `e613045cd06d9b95e9b1089c7b62b3709c6c76d7467ab950d1d47bb4f0fc5b87`.
