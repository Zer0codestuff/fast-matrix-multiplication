# Complete stabilization under anchored heavy hypergraph amplification

24 December 2026. Extension of [HYPERGRAPH.md](HYPERGRAPH.md) (BASE). Conditional on its named November 24 exact spectral geometry and rectangular rank, and December 22 three-site variance. This is a general grouped-product theorem, not an ordinary matrix multiplication exponent.

Let T be a direct sum of arbitrary fixed nonzero tensors T_i on k>=2 sites. Let H be a fixed hypergraph on those SAME sites, with positive integer weights ell_e and supports of cardinality >=2. There is at least one pair edge. Assume H admits a two-coloring splitting every edge. For integer q>=1 put H(q) equal to the grouped product of shared labels of widths q^{ell_e}, L=sum ell_e and L2=sum_{|e|=2}ell_e>0. A compatible cut splits EVERY heavy hyperedge. Then define

    c_i(S)=log_2 rank Flat_S(T_i)
    M_H=max_{S compatible} sum_i 2^{c_i(S)}.

A compatible cut is automatically nontrivial. Thus q^L M_H is a genuine flattening lower bound for T grouped H(q).

A critical partition P,F,C now means disjoint P,F,C covering all sites with P,C compatible and with c(P)=c(C) componentwise, attaining M_H. In each summand group P and C into two sites, retain F separate, and compress the two grouped banks to their actual supports. Let K_{P,C} be the direct sum of these cores. Its maximum flattening rank on ALL cuts might exceed M_H if cuts of T outside compatibility are considered; however every cut separating the two marked banks corresponds to a compatible old cut, since each heavy label meets both P,C. In the definition below only cuts separating the two marked banks are relevant: these cuts have rank <=M_H and some attain M_H. No condition on flattenings keeping both marked banks on one side is needed.

**General arbitrary coefficient theorem.** T grouped H(q) attains q^L M_H for some finite q (and hence every sufficiently large q) if and only if every critical core K_{P,C} attains Q M_H for some finite Q under the GROUPED product with a size-Q matrix BETWEEN ITS TWO MARKED BANKS.

This also sharpens BASE §5 for ordinary external stabilization: the critical core need only stabilize with the GROUPED matrix on its two boundary banks, not with an independent pair of new sites. The sufficient proof of BASE §5 already used its two endpoint copies there, and necessity follows by merging the two new external matrix sites into the grouped P,C respectively.

**Complete hypergraph decision.** If the old T_i themselves are arbitrary hypergraph tensors, write h_i for the total original label weight meeting P,F and not C (equal to that meeting C,F and not P), and pi_i=2^{c_i(P)}/M_H. For each critical partition let H_c=sum_i pi_i h_i and H_*=max H_c. Then

    Rtilde(T grouped H(q))=q^L M_H eventually  iff H_*=0.

If H_*>0, strict excess holds at EVERY finite q. Put b=log_2 q and A_c=sum ell_e over heavy labels with NO site in F; L2<=A_c<=L. If H_*>0 we also have

    max_c H_c^2/(4 A_c b) - O_T,H(b^-2)
      <= log_2(Rtilde/(q^L M_H))
      <= H_*^2/(4 L2 b)+O_T,H(b^-2).

In particular for arbitrary bipartite graph heavy amplifiers, L2=L and the leading correction is exactly H_*^2/(4 L b). More generally if a leading upper maximizing critical partition has A_c=L2, these two leading bounds agree. For general heavy hypergraphs we do NOT claim the exact leading coefficient when these constants differ. This is strictly broader than heavy graphs, since the non-pair supports can have any cardinality and overlap arbitrarily, subject only to the compatible cut and one pair anchor. No all-heavy-hypergraph assertion without the pair anchor; a lone GHZ does not compel a near-unit distance.

## 1. Anchored projection and compatible cut concentration

Fix a normalized spectral character on the old sites. Let nu_e be the shared price of each heavy hyperedge, so 0<=nu_e<=1. Set

    Delta=sum_e ell_e(1-nu_e).
    D=max_{|e|=2}nu_e=1-delta.

The heavy price is b(L-Delta), and delta<=Delta/L2. Select a heavy pair achieving D, use its endpoints A,B, and project every old site using BASE (3). For any heavy edge e define u_e=min_{x in e}t_x, v_e=max_{x in e}t_x, s_e=u_e+1-v_e. By BASE (6), and monotonicity on adding the two corresponding points to e,

    nu_e <= D(1-s_e)+k delta+4k sqrt(delta s_e).

If D>=1/2, rearrange and absorb half of the term D s_e by the square inequality to get

    s_e <= C_k[(1-nu_e)+delta].

Consequently the union of incompatible threshold intervals has measure f<=sum s_e=O_{k,H}(Delta). This quantitative improvement from the endpoint-sensitive geometry is essential: a merely O(sqrt(Delta)) bad-cut bound would destroy the leading law.

Contenders with actual full price >=b L+log M_H have Delta=O(1/b), since old prices are uniformly bounded by mode dimensions. Thus D>=1/2 and f<1 for large b. Condition the distribution of threshold cuts on the compatible ones. Its mean z_good differs from the original full mean z by O_T(f). Apply BASE (7) to the finite compatible profile family (if no nonmaximal profile use the same Jensen argument, and if only one profile the loss is zero). Choose c* maximizing the unconditioned mass of COMPATIBLE threshold occurrences of a maximal compatible profile (incompatible occurrences of the same numeric vector are excluded). Let s_all=1-mass_of_compatible_occurrences(c*). We obtain

    F(z) <= log M_H-gamma s_all+O_T,H(Delta),                            (1)

for some fixed gamma>0: the conditional bad-profile mass equals (s_all-f)/(1-f), the missing f is O(Delta), and F is fixed Lipschitz. This applies also if all compatible profiles are maximal; in the one-profile case s_all=f. As before P_i<=D z_i+O_T(sqrt(delta)), and here F(P_i) is exactly the normalized direct-sum price on all old sites. Near-contenders therefore obey

    (b-C)Delta + gamma s_all <= O_T(sqrt(delta)) <= O_T,H(sqrt(Delta)).

Hence Delta=O(b^-2), delta=O(b^-2), s_all=O(sqrt(Delta)), and c* has positive mass. Its first and last COMPATIBLE threshold cuts with that profile define P,C and u,v,s exactly as BASE. Both cuts compatible implies every heavy label meets BOTH P,C, because each must contain a site in the respective shore. Consequently EVERY assignment of F between P and C gives a compatible cut. In particular P,C nonempty.

## 2. Arbitrary core equivalence, with only a GROUPED boundary test

Necessity is direct. Group P,C, preserving separate F legs, and remove redundant old supports by local maps on the direct sum components. In each heavy label meeting both P,C, identify the copies at each grouped endpoint, and at every F site contract only that label's coordinate by the all-ones vector (each heavy label occupies its own Kronecker factor). This gives a wire of width q^ell_e on the two boundary banks. The resulting tensor is EXACTLY K_{P,C} grouped E_{q^L} on the marked banks. Its flattening rank separating those endpoints is at least q^L M_H. Any exact stabilization of the original therefore supplies the grouped boundary stabilization for every core. Once it holds for a marked-core q, it holds for larger q by the normalized spectrum: H_K+b d(P,C) and d<=1. This proof does not require the global max flatten rank of K to be M_H; rather, all endpoint-separating cuts are maximal at that value and the assumption of a grouped boundary stabilization also bounds every other spectral contribution.

Sufficiency follows by the BASE §5 localization argument, now detailed with the changed ledger. All finitely many critical cores in the hypothesis have a common grouped stabilizing parameter Q0 with b0=log_2 Q0. For the near-contender selected in §1, place its core at y_u,y_v and x_F after tail factorization. Its scale rho_c satisfies d_c=D(v-u)<=rho_c<=d_c+k(delta+4sqrt(delta s)) by BASE (6), so for core component prices p_i we have

    F(p_i/rho_c) <= log M_H+b0(1-d_c/rho_c).

This uses precisely the grouped core stabilization at its two actual endpoint sites. Convex support at c* gives the BASE (13) tangent estimate for e_i=p_i-d_c c_i^*:

    sum pi_i e_i <= O(delta+sqrt(delta s)).

Replace the interior threshold profiles between u,v by c* and call the mean z'. All incompatible cuts lie on the two tails because P,C compatible. Thus the same proof of (1) gives F(z')<=log M_H-gamma s+O(Delta), and ||z'-c*||<=O_T(s). The core tensor train along projected middle sites has internal cut ranks equal to original cuts (injective boundary maps). Its one-sided residual bound is e_i<=O(sqrt(delta)+s_all)=O(sqrt(Delta)). The true individual old price satisfies P_i<=D z'_i+e_i+O(sqrt(delta s)), with e_i bounded below by a fixed -W. Here F(D z') can exceed log M_H only by O(Delta). As in BASE §5, near-contender F(P_i)>=log M_H, positivity of the partial derivatives on the bounded segment and the one-sided upper force e_i>=-O(sqrt(Delta)). Thus Taylor error O(Delta); gradient shift O(s+delta) times residual O(sqrt(Delta)). The latter costs O(sqrt(Delta s)+Delta) since delta<=Delta/L2 and 0<=s<=1. Conclude

    F(P_i)<=log M_H-gamma s+O(Delta+sqrt(Delta s))
           <=log M_H+K Delta.

Combined with the heavy price b(L-Delta), no contender beats b L+log M_H for sufficiently large b. This proves the equivalence. It localizes arbitrary tensors but is not a full decision procedure for marked cores.

## 3. Complete hypergraph decision and leading bracket

For hypergraph T_i, apply BASE (8) to the critical partition: every assignment of F is compatible, hence both rank sums in the exponential Jensen proof are <=M_H. The structural conclusion is identical (balanced stars at each middle site; all other nonlocal original shared labels meet both endpoints; no internal middle label). In particular all threshold profiles between u and v are c*, so s=s_all. BASE §4 tail and core estimates give

    F(P_i)<= log M_H-gamma s+H_*sqrt(delta)
                    +O_T,H(Delta+sqrt(delta s))
           <=log M_H+H_*sqrt(delta)+K Delta
           <=log M_H+(H_*/sqrt(L2))sqrt(Delta)+K Delta.

Maximizing the full upper over Delta>=0 gives exactly H_*^2/[4 L2(b-K)] excess for b sufficiently large. If H_*=0 it gives eventual exactness.

If H_c>0 at some critical partition, group F into one site and P,C into the two others. All heavy labels now meet both endpoints, and those touching F have normalized full three-site shared price 1; the others (weight A_c) have pair price D. The old core is the exact triangle with A_i (old endpoint labels not meeting F) and balanced h_i,h_i, besides triple labels. Thus the same common VVW contact with D=1-t^2/4 and d(P,F)+d(C,F)=1+t/2 gives excess lower

    log_2 sum_i pi_i 2^{h_i t/2-A_i t^2/4} - b A_c t^2/4.

Its derivative at zero is H_c/2>0, so no finite q stabilizes. Take t=H_c/(b A_c) and Jensen to get the claimed sharp lower coefficient per critical partition. If H_*=0 all critical old cores have rank M_H by their literal label structure (rank upper by expanding shared label assignments, and matching outer flatten) and the general sufficiency also applies. No all-q exact curve or higher coefficient is asserted when heavy supports are not pairs.

## 4. Prior context and checks

Fresh arXiv/GitHub/Hexagon Dec24 search found standard external matrix stabilization of Liu 2611.00972 Thm5.1, Tomar 2612.00226v8 §7.7 rate, Zhou 2611.38525v3 hypergraph shared-label cut flattenings / two-colorability, and Grenfell 2612.03430v2 exact near-cut theory of ordinary graphs, but no grouped heavy hypergraph stabilization criterion with a shared pair anchor or arbitrary coefficient marked-core reduction. All these precise primary dependencies and scope boundaries are given in BASE. No new unconditional proof of those inputs, no ordinary exponent or benchmark. This extension is part of the same stabilization theorem family. The exact checker verifies the compatible profile structure, leading bounds and shared-price span algebra; the combined replay verifies the base and extension controls.
