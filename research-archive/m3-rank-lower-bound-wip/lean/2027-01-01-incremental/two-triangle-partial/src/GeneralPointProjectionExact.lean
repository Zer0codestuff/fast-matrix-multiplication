import CommonTopTenColumns

/-! Native common-column support with arbitrary fixed outer column.
An 8- or 9-label support has quotient rank exactly support minus 6
by fullpoint4/5 capacities and the native deletion budget. This is
the uniform final mirror bound, not a claim about arbitrary slices. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I Y:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem general_point_proj_cap {T:TTape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (a:Vec3 K) (ha:a≠0) (π:Mat3 K→ₗ[K]Y) (hker:π.ker=pointBank (Q:=Fin 3) a)
    (G:Finset I) (d:Fin 2) (hr:Module.finrank K (labelSpan (K:=K) (fun i=>π (T.U i)) G)≤d.val+1):
    G.card≤5+3*d.val:=by
  classical
  let E:=π.ker⊔labelSpan (K:=K) T.U G
  let tr:Mat3 K≃ₗ[K]Mat3 K:=Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K
  let M:=E.map tr.toLinearMap
  have hdim:Module.finrank K E≤d.val+4:=by
    have he:=span_plus_kernel_dim π T.U G
    change Module.finrank K E=Module.finrank K π.ker+_ at he
    rw [hker,pointBank_finrank a ha,Fintype.card_fin] at he
    omega
  have hM:Module.finrank K M≤d.val+4:=by
    rw [←(Submodule.equivMapOfInjective _ tr.injective E).finrank_eq]
    exact hdim
  have hrow:rowOnlyBank (P:=Fin 3) (K∙a)≤M:=by
    intro B hB
    refine ⟨B.transpose,?_,by change B.transpose.transpose=B;exact Matrix.transpose_transpose B⟩
    apply (le_sup_left : π.ker≤E)
    change B.transpose∈π.ker
    rw [hker];exact hB
  have hmem:∀i∈G,T.reverse.rotate.V i∈M:=by
    intro i hi
    refine ⟨T.U i,?_,rfl⟩
    exact (le_sup_right : labelSpan (K:=K) T.U G≤E) (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  fin_cases d
  · have hh:=exact_fullrow_four_capacity h.reverse.rotate hI a ha M hrow (by simpa using hM) G hmem
    simpa using hh
  · have hh:=exact_fullrow_five_capacity h.reverse.rotate hI a ha M hrow (by simpa using hM) G hmem
    simpa using hh

theorem general_commonCol_min {T:TTape} (h:T.BrentExact) (G:Finset I)
    (a:Vec3 K) (ha:a≠0) (R:Submodule K (Vec3 K)) (hR:Module.finrank K R=2)
    (hs:supported T G (commonColSlice a R)) (π:Mat3 K→ₗ[K]Y) (hker:π.ker=pointBank (Q:=Fin 3) a):
    Module.finrank K (labelSpan (K:=K) (fun i=>π (T.U i)) G)+6≤G.card:=by
  obtain ⟨Z,hZ,hli,hspan⟩:=M3NoConic.literal_basis_subset (K:=K) (fun i=>π (T.U i)) G
  have hc:=literal_basis_card (K:=K) (fun i=>π (T.U i)) G Z ⟨hZ,hli,hspan⟩
  have hπ:∀M∈pointBank (Q:=Fin 3) a,π M=0:=by intro M hM;apply LinearMap.mem_ker.mp;rwa [hker]
  have hh:=point_projected_native_budget_general h G Z a ha R hs π hπ hli
  rw [hR,Finset.card_sdiff,Finset.inter_eq_left.mpr hZ,hc] at hh
  omega

theorem general_commonCol_exact_rank {T:TTape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (hG:8≤G.card) (hG':G.card≤9)
    (a:Vec3 K) (ha:a≠0) (R:Submodule K (Vec3 K)) (hR:Module.finrank K R=2)
    (hs:supported T G (commonColSlice a R)) (π:Mat3 K→ₗ[K]Y) (hker:π.ker=pointBank (Q:=Fin 3) a):
    Module.finrank K (labelSpan (K:=K) (fun i=>π (T.U i)) G)+6=G.card:=by
  have hmin:=general_commonCol_min h G a ha R hR hs π hker
  by_contra hn
  by_cases hc:G.card=8
  · have hr:Module.finrank K (labelSpan (K:=K) (fun i=>π (T.U i)) G)≤1:=by omega
    have hcap:=general_point_proj_cap h hI a ha π hker G 0 hr
    norm_num at hcap;omega
  · have hr:Module.finrank K (labelSpan (K:=K) (fun i=>π (T.U i)) G)≤2:=by omega
    have hcap:=general_point_proj_cap h hI a ha π hker G 1 hr
    norm_num at hcap;omega

#print axioms general_point_proj_cap
#print axioms general_commonCol_min
#print axioms general_commonCol_exact_rank
end M3TwoTriangle
