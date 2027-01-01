import TwoTriangleScalars

/-! Scale every assigned label by a literal unit product. On solos
only the owned matrix is absorbed; on all five double/triple labels
the actual reciprocal scalar-product guards give every raw matrix
exactly. The ten unknown labels will keep identity scale. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns222}
namespace TriangleNormal
variable (N:TriangleNormal (K:=K) F) (L:TwoTriangleLabeling F)

noncomputable def termScale (i:Fin 11):TermScale K:=
  if i=7∨i=8 then ⟨(N.coeffU L i)⁻¹,N.coeffU L i*N.coeffW L i,(N.coeffW L i)⁻¹,
    by field_simp [N.coeffU_ne L i,N.coeffW_ne L i] <;>ring⟩
  else if i=9∨i=10 then ⟨(N.coeffU L i)⁻¹,(N.coeffV L i)⁻¹,N.coeffU L i*N.coeffV L i,
    by field_simp [N.coeffU_ne L i,N.coeffV_ne L i] <;>ring⟩
  else ⟨N.coeffV L i*N.coeffW L i,(N.coeffV L i)⁻¹,(N.coeffW L i)⁻¹,
    by field_simp [N.coeffV_ne L i,N.coeffW_ne L i] <;>ring⟩

theorem termScale_U (i:Fin 11) (h₀:i≠5) (h₁:i≠6):
    (N.termScale L i).u • N.U L i=(N.rawChart L).U i:=by
  rw [N.coeffU_eq L i h₀ h₁,smul_smul]
  by_cases hv:i=7∨i=8
  · simp [termScale,hv,N.coeffU_ne L i]
  · by_cases hw:i=9∨i=10
    · simp [termScale,hv,hw,N.coeffU_ne L i]
    · have hlt:i.val<5:=by
        have h7:i.val≠7:=fun he=>hv (Or.inl (Fin.ext he))
        have h8:i.val≠8:=fun he=>hv (Or.inr (Fin.ext he))
        have h9:i.val≠9:=fun he=>hw (Or.inl (Fin.ext he))
        have h10:i.val≠10:=fun he=>hw (Or.inr (Fin.ext he))
        have h5:i.val≠5:=fun he=>h₀ (Fin.ext he)
        have h6:i.val≠6:=fun he=>h₁ (Fin.ext he)
        omega
      have hp:=N.coeff_product_known L i hlt
      have he:(N.termScale L i).u*N.coeffU L i=1:=by
        simp only [termScale,if_neg hv,if_neg hw]
        rw [←hp];ring
      rw [he,one_smul]

theorem termScale_V (i:Fin 11) (h₀:i≠7) (h₁:i≠8):
    (N.termScale L i).v • N.V L i=(N.rawChart L).V i:=by
  rw [N.coeffV_eq L i h₀ h₁,smul_smul]
  have hv:¬(i=7∨i=8):=fun h=>h.elim h₀ h₁
  by_cases hw:i=9∨i=10 <;>simp [termScale,hv,hw,N.coeffV_ne L i]

theorem termScale_W (i:Fin 11) (h₀:i≠9) (h₁:i≠10):
    (N.termScale L i).w • N.W L i=(N.rawChart L).W i:=by
  rw [N.coeffW_eq L i h₀ h₁,smul_smul]
  have hw:¬(i=9∨i=10):=fun h=>h.elim h₀ h₁
  by_cases hv:i=7∨i=8 <;>simp [termScale,hv,hw,N.coeffW_ne L i]

end TriangleNormal
#print axioms TriangleNormal.termScale
#print axioms TriangleNormal.termScale_U
#print axioms TriangleNormal.termScale_V
#print axioms TriangleNormal.termScale_W
end M3TwoTriangle
