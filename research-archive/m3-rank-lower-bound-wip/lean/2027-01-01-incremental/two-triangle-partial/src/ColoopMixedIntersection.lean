import PureNativeFourRow

/-! Native pointbank plus old mixed Y and native rowbank plus Y.
Their intersection consists precisely of the new dyad and Y when
its last column coordinate is nonzero. We use only the containment
required by the actual owned slots. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def oldMixedY : Mat3 K:=dyad (![1,0,0]:Vec3 K) ![1,1,0]

theorem point_row_mixed_intersection (a r:Vec3 K) (ha:a 2≠0) (M:Mat3 K)
    (hcol:M∈pointBank (Q:=Fin 3) a⊔K∙(oldMixedY:Mat3 K))
    (hrow:M∈rowOnlyBank (P:=Fin 3) (K∙r)⊔K∙(oldMixedY:Mat3 K)):
    ∃ c d:K,M=c • dyad a r+d • oldMixedY:=by
  obtain ⟨A,hA,Y,hY,hM⟩:=Submodule.mem_sup.mp hcol
  obtain ⟨B,hB,Z,hZ,hM'⟩:=Submodule.mem_sup.mp hrow
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hY
  obtain ⟨e,he⟩:=Submodule.mem_span_singleton.mp hZ
  have hrowA:A.row 2∈K∙r:=by
    have heq:A.row 2=B.row 2:=by
      funext q
      have h1:=congrFun (congrFun (hM.trans hM'.symm) (2:Fin 3)) q
      rw [←hd,←he] at h1
      fin_cases q <;>simpa [Matrix.row,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,oldMixedY,dyad,Matrix.vecMulVec_apply] using h1
    rw [heq];exact hB 2
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hrowA
  have hAe:A=(c/a 2) • dyad a r:=by
    ext p q
    obtain ⟨u,hu⟩:=Submodule.mem_span_singleton.mp (hA q)
    have hp:=congrFun hu p
    have h2:=congrFun hu (2:Fin 3)
    have hcq:=congrFun hc q
    change u*a p=A p q at hp
    change u*a 2=A 2 q at h2
    change c*r q=A 2 q at hcq
    have hu':u=c*r q/a 2:=by
      apply mul_right_cancel₀ ha
      rw [h2,←hcq,div_mul_cancel₀ _ ha]
    rw [←hp,hu']
    simp [Matrix.smul_apply,smul_eq_mul,dyad,Matrix.vecMulVec_apply]
    ring
  refine ⟨c/a 2,d,?_⟩
  rw [←hM,hAe,hd]

#print axioms point_row_mixed_intersection
end M3TwoTriangle
