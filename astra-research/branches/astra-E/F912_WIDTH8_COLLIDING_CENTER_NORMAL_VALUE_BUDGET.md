# F912. Width-eight center collisions have an exact four-unit budget of distinct normal values

Private width-eight geometric obstruction for **all** saturated Laurent arcs (arbitrary pole depth and arbitrary coincidences). Let (pin D) range over the distinct primitive short residue rays. In the fixed affine unit-pivot trivialization let (k_p) be the number of distinct normal residues (det(A_i)/epsilon^mmodepsilon) among ALL labels centered at p. Then
[
                 sum_p (k_p-1)le4.                            	ag{1}
]
All points where (k_p>1) must lie scheme-support-wise on one ruling. More generally one may add to each p's set of normal values the scalar values of actual divisorial torsion branches smooth at p, as described below, and sum ((|mathcal V_p|-1)_+) over any finite set of points. Multiplicities of labels **with the same value** are not counted by this bound.

## 1. Count all occupied spectral clusters, not just two

At p take the paired formal coefficient-ring model of F804/F884/F890, writing the monic native support as (zI-B), where (Binepsilon^moperatorname{Mat}_8). The actual image sheaf is the preimage of a saturated rank-four submodule M in the free coefficient module; reduction embeds it as the actual normalized surface kernel (S). Integral Hensel projectors for the distinct residue eigenvalues of (B/epsilon^m) split M and the free module since M is stable under (B/epsilon^m), as in F884 §1. A direct summand in any cluster would give a free coefficient quotient and hence a length-one free (zI-B) presentation in the native ambient ring; its actual image preimage would be locally free (split unit native pivots and apply Schanuel). Conversely, if the mod-maximal-ideal image of M in that cluster has its full generic rank, a unit minor lifts a free direct summand equal to M by saturation. Thus each non-free cluster loses at least one of the four physical kernel ranks in (S(p)).

Each distinct normal residue of an actual generic short center requires its own non-free cluster, exactly as F890 §2: the center specializes with (
u(z)ge m) (F851), (z/epsilon^m-B/epsilon^m) is invertible there in all other residue clusters, and the actual term-image direct sum is singular at that center. Repeated actual centers do not invalidate this use: a direct sum containing a non-free local summand cannot be free. This works independently for the swapped paired image. Therefore
[
                operatorname{rank} S(p)le4-k_p
]
on either orientation, regardless of how many terms share any one cluster.

One can also add a scalar from an actual irreducible torsion component at any point where it is smooth: F885 gives exactly one positive elementary divisor at the generic point of each such component, even if its multiplicity is >1. The subsheaf annihilated by its reduced equation, modulo zero-dimensional torsion, is rank one and a line locally at a smooth p. The induced normal operator acts by a scalar section there. Its residue spectral projector acts as identity on that line on its localization at p, so that cluster still has nonzero divisorial torsion in the special coefficient quotient. It too cannot be a free cluster. Only distinct scalar values are added; multiple branches with one common scalar do not improve the count. At a singular branch point one needs a separate extension/descent check, not made here.

## 2. Transfer the fiber loss to a uniform finite length budget

Choose a generic first-three physical projection on either orientation. By F885 §§1–3 its *actual* finite cokernel T has length four and is isomorphic to the one surviving ruling-supported filtration slot. At any p its fiber dimension is at least (3-operatorname{rank}S(p)), since it is the quotient of the physical three-space by the image of the projection of (S(p)). Hence (operatorname{length}_p Tge(k_p-1)_+), or the same with the combined distinct branch-value set (mathcal V_p). Summing gives (1), and forces support of every positive contribution onto the single ruling carrying T. This is not a degree argument on the number of center labels and does not infer a bound on coincident same-value centers.

## 3. Additional filter from literal long residues

For example fix one projective head class G with first/second rulers (u_G,
u_G). At a different residue point p with (u(p)
e u_G), the actual S fiber on the C side contains all (C_i^0(u(p))) for (iin G) by the same exterior multiplier as F910 §1. Thus (k_ple4-dimoperatorname{span}_{iin G}C_i^0(u(p))). The dual bound holds when (
u(p)
e
u_G). These are actual pointwise containments and in particular can constrain collision sites from any verified complete residue spans, without assuming independent short head evaluations.

The two-cluster argument F890 used one value from a simple quartic and one from a distinct center. Here the number counted is the full occupied spectral-value set with coincident centers allowed and no double-pole assumption. This does not close the surviving case of arbitrarily many labels in one local spectral cluster.
