# D693. A fixed-size affine-parameter family of integer flip instances with undecidable first reduction

Private, follows the audited C888/C889. A stronger resource statement does not require the matrix size, packet allowance, or number of products to vary at all.

## Statement

There exist absolute finite constants N0,k0,L0 and an explicit family of ordinary exact N0-square integer schemes T(a), indexed by a single sufficiently large integer a, such that:
- every input has L0 products, **both input-factor banks are fixed**, and every output-factor entry is affine in a;
- starting schemes are shared-factor irreducible;
- under exact count-preserving refactors of up to k0 products, whether a first 2→1 shared-factor fusion is reachable is undecidable;
- whether an immediate smaller exact packet of size at most k0 exists, and whether such a packet ever becomes reachable, are undecidable on the same family.

Fixing any rational 0<alpha<2 one can instead select N0 once big enough to take k0=floor(N0^alpha). No unknown running-time phenomenon is being claimed about fixed finite fields: coefficients range over **unbounded integers**. Negative paths may use arbitrarily large integral coefficients; the use of unbounded integers is essential. Positive paths still need only one unbounded-integer exact refactor of the entire core and a subsequent merge. There is no claim for elementary two-product-only paths, bounded coefficients, rational H10, smaller actual multiplication rank, or computational universality of a particular controller.

## 1. Fixed polynomial labels with exactly one varying specified entry

By the DPRM theorem in its isolated-parameter form, choose a fixed polynomial P(x_1,...,x_s) whose values on nonnegative integral tuples represent one recursively enumerable undecidable set of nonnegative integers. See [Matiyasevich's exposition of parameter isolated as Q(x)=a](https://www.scholarpedia.org/article/Matiyasevich_theorem) and [Jones's Universal diophantine equation](https://doi.org/10.2307/2273588). Replace each nonnegative variable by a sum of four integer squares to view the same range on all integer tuples. P remains one fixed nonconstant integer polynomial. Discard the finite set of a with a≤max(1,P(0)); the remaining membership problem is still undecidable because a finite initial segment is decidable by a finite table.

Construct Shitov's formal label set sigma(P), H(P) and U **once** for this one fixed polynomial. Fix every entry that is a formal constant dot product, and leave all others stars except exactly the ordered position ((0,0,1),(1,0,P)), where the specified value is now a. This is the only changing matrix entry. The 3×3 fixed identity anchor is unaffected. By the same constant-dot propagation in Shitov Lemma 11, as explicitly audited for C888, any anchored rank-three completion is the evaluation U(x)^T U(x). At its last test one now reads P(x)=a, not P(x)=0. Conversely evaluation at any such x gives a genuine completion. The same-class projector representative rigidity proof only compares pairs of normalized completed U(x) values, so it remains valid at any a. It never uses the numeric zero at the last test. A known rank-at-most-four completion is

    W0 + (a−P(0)) E_test,      W0=U(0)^T U(0),

and its dyadic formula is given by the three fixed Gram rows plus this one nonzero rank-one amendment. The star positions and their filled values in that start are **constant**, since E_test is at a specified cell.

The masked core's tensor S(a) is affine in a (with variable direction one fixed coordinate entry at decoder c0), has R=τ+4 literal integer start terms for the fixed number τ of stars, and rational rank either R−1 or R. Exactly as in C888 it has integer tensor rank R−1 iff P(x)=a has an integer solution; otherwise its rank over Z is R. That integer implication uses actual zeroth slices of exactly three nonzero-anchor terms to obtain an integral Gram completion, not just rational projective normalization. The startup shared-factor irreducibility argument of C889 is unchanged, since the nonzero scalar a−P(0) changes no factor ray.

## 2. A fixed-size affine family of whole ordinary formulas

All three physical embedding dimensions are constant. Pick N0 large enough for them and the fixed (k0+2)-independent ballast feature sites, with fixed k0>=R; if prescribed by alpha<2, set k0=floor(N0^alpha) after choosing that fixed N0 large enough. This is possible since the feature dimension of the characteristic-zero joint Vandermonde stencil is O(k0), whereas each physical dimension is N0². The ordinary tensor T_N0 is fixed.

The residual T_N0−S(a) has constant coordinate coefficients at every location but one, where it is t−a, t in {0,1}. This is nonzero for the chosen a. Its literal support is therefore fixed. Assign unique tags once to its fixed coordinate anchors. Use C886/C889 characteristic-zero Vandermonde finite differences with parameter k0+2. Perturbation entries, weights, feature positions, and anchor overlap suppression are all fixed. Absorb the affine coefficient in leg C of every varying residual anchor and the core correction (and put the finite-difference signs/weights in C as well). The only parameter dependence is this single affine anchor coefficient in the reconstructed output-factor bank for each nonzero node of the special residual anchor. Both whole input-factor banks stay literally fixed. All factors remain integral and nonzero: a feature perturbation has k0+3 surviving sites even after one anchor overlap, so it cannot be wiped out by the affine term. Every formula belongs to the exact ordinary N0-square tensor, with L0 fixed. In fact only one starting core factor entry and the corresponding one factor entry in each node of one residual stencil carry any parameter dependence. No numerical factoring, denominator growth, or decidability oracle is used to compile a.

## 3. Decision transfer and scope

The C888 immediate shrinking-packet argument and the C889 at-most-two-disturbed-atoms induction use just the fixed rational lower bound R−1, exact `R` initial core length, and the requirement that up to k0+2 original exterior terms are independently labelled modulo the core. All have been preserved pointwise in a. In particular for an integrally negative but rationally solvable parameter one must still use C889's one-extra-term lemma during length-preserving moves; the parameter specialization does not bypass that argument. Decide any of the stated predicates on this fixed ordinary family and one would decide membership in the selected nonrecursive set, a contradiction.

This result does not claim that fixed-size *abstract* integer tensor rank was not already implied by combining Shitov and DPRM. The point here is fixed ordinary matrix tensor, fixed size and product count of an explicit correct computational formula, a fixed local arity allowance, and affine one-parameter variation of its literal slots. Primary reference for the completion machinery: [Shitov, §§4–5](https://arxiv.org/abs/1611.01559); independent C888/C889 audit in the handoff conversation. No posting or priority claim.
