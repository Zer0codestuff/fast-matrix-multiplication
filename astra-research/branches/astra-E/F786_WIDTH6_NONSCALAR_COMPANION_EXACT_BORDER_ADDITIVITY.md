# F786. Relation-span companions beside full ⟨2,2,6⟩: exact border additivity

Private result for adversarial audit, using F751 and F756/F766. Over the algebraic closure of any field, let (M=⟨2,2,6⟩) and let (S=\sum_{i=1}^{r}a_i\otimes b_i\otimes c_i) share the four-dimensional short space (A), but use disjoint (B_s,C_s) in the two long legs. Assume the nonzero factors and the two exact relation-span tests of F751:
$$
  \operatorname{span}_i(
ho_i\otimes a_i)=R_D^*\otimes A,qquad
  R_D=\ker(k^r\to D_s),quad D=B,C ,
$$
where (
ho_i) is restriction of the (i)-th coordinate to (R_D). Then
$$
  \underline R_{\rm geom}(M+S)\ge 19+r .
$$
This is equality in characteristic zero and for every positive characteristic at least seven: use the exact Laurent upper F757 or C994 (char 7), plus the explicit (r)-term spectator. The companion itself has ordinary/geometric border rank (r) by F751. The statement also applies to the actual three-leg disjoint sum if its short factors can be mapped to (A) preserving the two tests; restriction to the shared version gives the lower, juxtaposition gives the upper. No claim is made for arbitrary companions, or for equality in characteristic (2,3,5).

Unlike the F765 conditional non-scalar observation, **no lifting of every spectator map (Q\to H_s)** is assumed. The relation-span condition provides a *negative-quotient obstruction injection*, a different use of the same constituent data.

## 1. Recall the paired saturation reduction

Use the notation of F747/F750/F751/F756. Let (X=\mathbb P(A)), (Q) its universal quotient, (U=\Lambda^2 Q), (D_{\rm quad}=\mathbb P^1\times\mathbb P^1) the rank-one quadric, (\iota:D_{\rm quad}\hookrightarrow X). Single width: (K_w:G_w=Q^2\to F_w=U^2) is injective with cokernel (\iota_*L), (L=\mathcal O(3,0)), and (N_{D_{\rm quad}/X}=\mathcal O(2,2)).

The smallest possible geometric border rank from the generic wedge rank is (18+r). Suppose it is attained. F751 says the spectator's actual wedge image (H_s) is embedded as (\bigoplus_i T_i), (T_i=Q/\mathcal O\cdot a_i), with torsion-free cokernel and finite exceptional locus on (X), and similarly on the paired side. F750's codimension-one lattice/curve duality argument applies as explicitly detailed in F765: the spectator cokernels cancel exactly in K-class and split as the equal-rank torsion-free quadrants at the special fiber; thus the active width-six quotients have the same invariants as F756. The width torus fixes the source/image data for the spectator and distinguishes its zero weight from the six active weights. Take a proper Quot fixed point with genuine rank-((18+r)) generic data as in F756. On either original orientation the special fiber is
$$
 H_0=F_w^2\oplus G_w^3\oplus P\oplus H_s ,\qquad
 0\to G_w\to P\to\iota_*S_0\to0,quad S_0=\mathcal O(0,-3).
$$
Here (G_w^3) are the plain weights and (P) is the degree-((3,3)) modified slot. All maps from native source widths are their actual specializations, not just class data. The generic genuine (H_\eta) is a direct sum of (18+r) quotients (Q/\mathcal O\cdot a_{i,\eta}).

Quotient the total (H) by images of the fixed three plain (G_w) widths and the modified (G_w\subset P). The source map is injective at the special fiber, so the resulting $\overline H$ is flat. The exact special summands now are
$$
 \overline H_0=J_0\oplus N_0,\qquad J_0=F_w^2\oplus H_s,\quad N_0=\iota_*\mathcal O(0,-3).
$$
The remaining native map (G_{\rm test}=G_w^2\oplus (B_s^*\otimes Q)\to\overline H) specializes into (J_0). On the spectator it is exactly (v\mapsto ((\lambda(b_i))\pi_i(v))_i) on each source (\lambda\otimes v), with the standard quotient (\pi_i:Q\twoheadrightarrow T_i). All coefficient directions are those of this actual (K_S), no saturation enlargement of source is used.

## 2. Injectivity on Ext under the native tests

For a high full width, precomposition (\operatorname{Ext}^1(F_w,N_0)\to\operatorname{Ext}^1(G_w,N_0)) is injective since (\operatorname{Ext}^1_X(\iota_*L,N_0)=0). Indeed the outer terms of the Cartier low-degree local-to-global sequence are (H^1(\mathcal O(-3,-3))) and (H^0(\mathcal O(-1,-1))), both zero.

For the spectator, (H^0(N_0)=0), hence the exact sequences (0\to\mathcal O\xrightarrow{a_i}Q\to T_i\to0) identify
$$
 \operatorname{Ext}^1_X(T_i,N_0)
 = \ker[\operatorname{Ext}^1_X(Q,N_0)\xrightarrow{a_i^*}H^1_X(N_0)] .
$$
Also (\operatorname{Ext}^1_X(Q,N_0)=H^1_{D_{\rm quad}}(Q|_D^*\otimes S_0)) embeds in (A^*\otimes H^1_{D_{\rm quad}}(S_0)) by the dual Euler sequence because (H^0(S_0(1,1))=H^0(\mathcal O(1,-2))=0). Under that embedding the arrow (a_i^*) is literal contraction against (a_i), by functoriality of the evaluation (A\otimes\mathcal O\to Q).

Now take a tuple ((e_i)_i\in\operatorname{Ext}^1_X(H_s,N_0)) killed by precomposition with the native (B_s^*\otimes Q\to H_s). In the larger tensor product it lies in (R_B\otimes A^*\otimes H^1(S_0)): the vanishing is exactly \(\sum_i b_i\otimes e_i=0\) after the injective embeddings. But it also satisfies \(e_i(a_i)=0\) in every coordinate. The induced map
$$
 R_B\otimes A^*\otimes H^1(S_0)\to k^r\otimes H^1(S_0),\quad
 e\longmapsto ((\rho_i\otimes a_i)(e))_i
$$
is injective by the relation-span test in the statement, tensored with a vector space. Thus all (e_i=0). Taking the direct sum with the two full widths proves
$$
 \operatorname{Ext}^1_X(J_0,N_0)\hookrightarrow\operatorname{Ext}^1_X(G_{\rm test},N_0).
$$
This remains exact at repeated centers and in small characteristic; no transversality in the a_i and no division is used.

## 3. Formal conclusion and control

We have (\operatorname{Hom}(Q,N_0)=0) since (Q_D^*\subset A^*\otimes\mathcal O_D) and (H^0(S_0)=0). Thus the quotient-lifting induction of F766 applies: at each order the extension of current kernel into (N_0) becomes split after precomposition with the liftable native test maps, hence splits by the displayed injection; the residual map to (N_0) is zero because every test source is a sum of (Q). After completion algebraize the compatible flat quotients to (\overline H\twoheadrightarrow N) by existence for coherent sheaves on projective space. Nonzero (N_0) gives nonzero (N_\eta) (constant Hilbert polynomial). Semicontinuity gives (\operatorname{Hom}(Q,N_\eta)=0), contradicting that \(\overline H_\eta\), and hence its quotient, is a quotient of a direct sum of (Q)'s. This excludes saturation.

A concrete non-scalar family is the F751 rectangular circuit with (r=4d) and (B_s,C_s) each dimension (3d), independent relation spaces whose restriction to each of four blocks of (d) coordinates is an isomorphism, and (a_i) the four basis vectors blockwise. The common-first-leg formats (4\times(12+3d)\times(12+3d)) then have exact geometric border rank (19+4d) in the indicated characteristics. Already (d=1) gives an explicit (4\times15\times15) tensor of exact geometric border rank 23 with a coupled rank-four non-scalar addend, not a sum of scalar attachments.

Prior boundary: general geometric border-rank direct-sum additivity is false (Schönhage). Hankel-summand work by Jianze Li (arXiv:2610.24982) proves a different scoped complex result (two Hankel summands for border rank); neither matrix-multiplication-plus-companion conclusion nor the shared-leg formulation here is claimed to follow from it. This result is independent of the still-open width-eight single-divisor punctual profile.
