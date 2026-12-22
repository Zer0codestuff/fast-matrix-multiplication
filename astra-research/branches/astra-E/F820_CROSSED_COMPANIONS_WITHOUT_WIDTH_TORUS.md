# F820. Remove the single-width assumption for admissible crossed companions

Private scope-strengthening of F813. Allow every added scalar input beta_j to cross into an arbitrary linear combination U_j in A⊗C_old, spread over many native widths. Again require its scalar-kernel wedge U_j∧a_j to have an actual global cancelling lift K_M(v_j), v_j∈H⁰(Q^(2t)). There is no longer any assumption under which a width torus can preserve the entire crossed tensor. The same lower 3t+r+1 holds for odd t and t∈{2,4,6}, any characteristic; no matching upper is implied outside witnessed families.

## 1. Paired classes do not need one-width assignment

Exactly F813 §1: the kernel columns (v_j,a_j at its spectator j) project onto the scalar wedge kernels, so the exact left enclosure and right finite point correction hold. Off those finitely many centers, their scalar projections are independent and both discarded cokernels are locally free. Reduced paired determinant comparison and enlarged right normalization give the same F747 Chern numbers. This excludes the odd cases and t=2,4.

## 2. At t=6 the two high widths are intrinsic

At equality the left normalized actual kernel S⊂O_D^6 is locally free rank three, with S* generically globally generated, c1=(3,3), c2=0. It splits as O_D²⊕O_D(3,3), dually S≅O_D²⊕O_D(-3,-3), WITHOUT choosing a torus-fixed point:

* In a generically generated bundle with these Chern classes, saturate one nonzero section to a line O_D(A); the quotient torsion-free hull is generically generated with determinant B, A+B=(3,3). The F747 c2 calculation gives A·B=0 and no punctual defect, with both classes effective. Since both total components are positive, one of A or B is zero.
* If A=0, induct on the quotient rank; Ext¹(O(3,3),O)=H¹(O(-3,-3))=0 and trivial summands also split. If B=0, the quotient is trivial: generically independent global generators have a nowhere-zero constant determinant. Ext¹(O,O(3,3))=H¹(O(3,3))=0. This proves the claimed split in all characteristics.

The constant O² maps to O_D^6 by two fixed independent width vectors, defining W_high. Pick any linear complement W_low. Projection of the remaining O(-3,-3) into O⊗W_low is injective as a sheaf (otherwise the inclusion S⊂O_D^6 is not generically injective), and realizes S as the direct sum of the constant high subspace and that projected line. It need not be a constant line and can vanish along curves. All statements thus apply to the actual paired feasible point of any chosen genuine DVR arc, without fixation.

## 3. Residual low summand and formal lift

On the left the ambient reduced target is F_red=F_M⊕⊕T_j where T_j is the scalar wedge image. Its canonical residual map rho:F_red→i_*L⊗W is the coker map of K; on F_M it is the standard native coker. It may have nonzero spectator contributions. The special H0 is exactly the preimage of i_*L⊗S in this ambient. Since W_high is wholly in S, the full old-output high block F_high=(Λ²Q)^4 lies in H0. Directly split the ambient by old F_high and fixed complementary old widths+spectators. Then

    H0 = F_high ⊕ H_low,
    0 → G_low^red → H_low → i_*O_D(0,-3) → 0.

The second equality holds from the projected actual native map into the low ambient: its ordinary old block is K_M on W_low, and its spectator crossings are the projections of the old U_j, still with cancelling lifts given by projections of v_j. Its image G_low^red is precisely the kernel of rho mod W_high, by the same left triangular exact sequence. It has the exact resolution 0→O^r→Q^(8+r)→G_low^red→0. In particular no hidden split of the spectator residuals is asserted.

Take fixed G_high to be only the four old Q inputs in W_high, mapping under the special tensor by the ordinary K_high into F_high. Low sources are the other eight old Q inputs and all r spectator inputs. Hom(Q,H_low) is covered by projections of those fixed low sources (Hom(Q,i_*O(0,-3))=0 and the resolution above); any spill into F_high is absorbed by Hom(Q,F_high). Therefore the Hom spanning test of F756 applies.

The Ext pullback into H_low is exactly the major-width computation of F813 §3 with Q^(8+r) replacing Q^(2+m_w). In detail H⁰(G_low^red|D(-1,2))=2(8+r) since O_D(-1,2) has vanishing H⁰/H¹ and G_low^red is torsion-free on X. Its restriction sequence with H_low has ends O_D(-3,-3) and O_D(-1,-1), with the same vanishings. Cartier Ext¹(i_*L,H_low) has dimension 2(8+r). Hom(U0,H_low)=0 for U0=Λ²Q by Euler and the resolution; Hom(Q²,H_low) has dimension 2(8+r). Exactness proves injectivity from Ext¹(U0²,H_low) to Ext¹(Q²,H_low), per old high width, while Ext¹(U0,F_high)=0.

The actual varying maps now admit the identical compatible F756 lifting of F_high→H. The generic H is the direct sum of the term images Q/Oa, receiving no nonzero Hom from Λ²Q. Contradiction. The argument does not assume the ambient or the degeneration preserves the high/low decomposition beyond the special fiber.

Thus the old width torus was a sufficient way to choose the two high labels, not necessary even on the pure width-six equality chart. This extension does not assert handling of width-eight c2-positive or remaining curvilinear cases.
