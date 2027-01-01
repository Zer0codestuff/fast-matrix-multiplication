import TwoTriangleKnownRays

/-! Allowed literal per-term scalings are determined by the non-own
chart rays. On all double/triple labels the product of the three
scalars is one by the actual reciprocal station identity. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

theorem scalar_product_eq_one (A X Y Z U V W:Mat3 K) (hA:A≠0)
    (ht:Matrix.trace (A*X)=1) (hp:Y*Z=A) (u v w:K)
    (hU:U=u • X) (hV:V=v • Y) (hW:W=w • Z)
    (ho:Matrix.trace (A*U) • (V*W)=A):u*v*w=1:=by
  have he:(u*v*w) • A=A:=by
    rw [hU,hV,hW,Matrix.mul_smul,Matrix.trace_smul,Matrix.smul_mul,Matrix.mul_smul,ht,hp] at ho
    simpa [smul_smul,smul_eq_mul,mul_assoc] using ho
  have hz:(u*v*w-1) • A=0:=by rw [sub_smul,he,one_smul,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hA)

abbrev RawChart (K:Type*) [Field K]:=M3Foundation.TwoTriangle.Chart K

theorem raw_A0_left (C:RawChart K):Matrix.trace (normalA 0*C.U 0)=1:=by
  simp [normalA,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,
    M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.hh,dyad,
    Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ]
theorem raw_A0_right (C:RawChart K):C.V 0*C.W 0=normalA 0:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [normalA,M3Foundation.TwoTriangle.Chart.V,
    M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,
    M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.hh,dyad,
    Matrix.mul_apply,Fin.sum_univ_succ]

theorem raw_A1_left (C:RawChart K):Matrix.trace (normalA 1*C.U 1)=1:=by
  simp [normalA,flip2,M3Foundation.TwoTriangle.Chart.U,
      M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.trace] <;>ring
theorem raw_A1_right (C:RawChart K):C.V 1*C.W 1=normalA 1:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [normalA,flip2,M3Foundation.TwoTriangle.Chart.V,
      M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring

theorem raw_A2_left (C:RawChart K):Matrix.trace (normalA 0*C.U 2)=1:=by
  simp [normalA,flip2,M3Foundation.TwoTriangle.Chart.U,
      M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.trace] <;>ring
theorem raw_A2_right (C:RawChart K):C.V 2*C.W 2=normalA 0:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [normalA,flip2,M3Foundation.TwoTriangle.Chart.V,
      M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring

theorem raw_A3_left (C:RawChart K):Matrix.trace (normalA 1*C.U 3)=1:=by
  simp [normalA,flip2,M3Foundation.TwoTriangle.Chart.U,
      M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.trace] <;>ring
theorem raw_A3_right (C:RawChart K):C.V 3*C.W 3=normalA 1:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [normalA,flip2,M3Foundation.TwoTriangle.Chart.V,
      M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring

theorem raw_B4_left (C:RawChart K):Matrix.trace (normalB 0*C.V 4)=1:=by
  simp [normalB,flip2,M3Foundation.TwoTriangle.Chart.V,
      M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.trace] <;>ring
theorem raw_B4_right (C:RawChart K):C.W 4*C.U 4=normalB 0:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [normalB,flip2,M3Foundation.TwoTriangle.Chart.W,
      M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.mul_apply,Fin.sum_univ_succ] <;>ring

theorem normalA_ne [IsAlgClosed K] (j:Fin 2):(normalA j:Mat3 K)≠0:=dyad_ne_zero _ _ (triCol_ne j) (triRow_ne j)
theorem normalB_ne [IsAlgClosed K] (j:Fin 2):(normalB j:Mat3 K)≠0:=dyad_ne_zero _ _ (triCol_ne _) (triRow_ne _)

variable {I:Type*} [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns222}
namespace TriangleNormal
variable (N:TriangleNormal (K:=K) F) (L:TwoTriangleLabeling F)


noncomputable def coeffU (i:Fin 11):K:=
  if h₀:i=5 then 1 else if h₁:i=6 then 1 else Classical.choose (N.knownU_ray L i h₀ h₁)
theorem coeffU_ne (i:Fin 11):N.coeffU L i≠0:=by
  classical
  unfold coeffU
  split
  · exact one_ne_zero
  · split
    · exact one_ne_zero
    · exact (Classical.choose_spec (N.knownU_ray L i ‹i≠5› ‹i≠6›)).1
theorem coeffU_eq (i:Fin 11) (h₀:i≠5) (h₁:i≠6):
    N.U L i=N.coeffU L i • (N.rawChart L).U i:=by
  simp only [coeffU,dif_neg h₀,dif_neg h₁]
  exact (Classical.choose_spec (N.knownU_ray L i h₀ h₁)).2

noncomputable def coeffV (i:Fin 11):K:=
  if h₀:i=7 then 1 else if h₁:i=8 then 1 else Classical.choose (N.knownV_ray L i h₀ h₁)
theorem coeffV_ne (i:Fin 11):N.coeffV L i≠0:=by
  classical
  unfold coeffV
  split
  · exact one_ne_zero
  · split
    · exact one_ne_zero
    · exact (Classical.choose_spec (N.knownV_ray L i ‹i≠7› ‹i≠8›)).1
theorem coeffV_eq (i:Fin 11) (h₀:i≠7) (h₁:i≠8):
    N.V L i=N.coeffV L i • (N.rawChart L).V i:=by
  simp only [coeffV,dif_neg h₀,dif_neg h₁]
  exact (Classical.choose_spec (N.knownV_ray L i h₀ h₁)).2

noncomputable def coeffW (i:Fin 11):K:=
  if h₀:i=9 then 1 else if h₁:i=10 then 1 else Classical.choose (N.knownW_ray L i h₀ h₁)
theorem coeffW_ne (i:Fin 11):N.coeffW L i≠0:=by
  classical
  unfold coeffW
  split
  · exact one_ne_zero
  · split
    · exact one_ne_zero
    · exact (Classical.choose_spec (N.knownW_ray L i ‹i≠9› ‹i≠10›)).1
theorem coeffW_eq (i:Fin 11) (h₀:i≠9) (h₁:i≠10):
    N.W L i=N.coeffW L i • (N.rawChart L).W i:=by
  simp only [coeffW,dif_neg h₀,dif_neg h₁]
  exact (Classical.choose_spec (N.knownW_ray L i h₀ h₁)).2

theorem coeff_product_known (i:Fin 11) (hi:i.val<5):
    N.coeffU L i*N.coeffV L i*N.coeffW L i=1:=by
  let C:=N.rawChart L
  fin_cases i
  · exact scalar_product_eq_one _ _ _ _ _ _ _ (normalA_ne 0)
      (raw_A0_left C) (raw_A0_right C) _ _ _
      (N.coeffU_eq L 0 (by decide) (by decide)) (N.coeffV_eq L 0 (by decide) (by decide))
      (N.coeffW_eq L 0 (by decide) (by decide)) (N.Aown L 0 0 (by decide))
  · exact scalar_product_eq_one _ _ _ _ _ _ _ (normalA_ne 1)
      (raw_A1_left C) (raw_A1_right C) _ _ _
      (N.coeffU_eq L 1 (by decide) (by decide)) (N.coeffV_eq L 1 (by decide) (by decide))
      (N.coeffW_eq L 1 (by decide) (by decide)) (N.Aown L 1 1 (by decide))
  · exact scalar_product_eq_one _ _ _ _ _ _ _ (normalA_ne 0)
      (raw_A2_left C) (raw_A2_right C) _ _ _
      (N.coeffU_eq L 2 (by decide) (by decide)) (N.coeffV_eq L 2 (by decide) (by decide))
      (N.coeffW_eq L 2 (by decide) (by decide)) (N.Aown L 2 0 (by decide))
  · exact scalar_product_eq_one _ _ _ _ _ _ _ (normalA_ne 1)
      (raw_A3_left C) (raw_A3_right C) _ _ _
      (N.coeffU_eq L 3 (by decide) (by decide)) (N.coeffV_eq L 3 (by decide) (by decide))
      (N.coeffW_eq L 3 (by decide) (by decide)) (N.Aown L 3 1 (by decide))
  · have he:=scalar_product_eq_one _ _ _ _ _ _ _ (normalB_ne 0)
      (raw_B4_left C) (raw_B4_right C) _ _ _
      (N.coeffV_eq L 4 (by decide) (by decide)) (N.coeffW_eq L 4 (by decide) (by decide))
      (N.coeffU_eq L 4 (by decide) (by decide)) (N.Bown L 4 0 (by decide))
    change N.coeffU L (4:Fin 11)*N.coeffV L 4*N.coeffW L 4=1
    calc
      _=N.coeffV L 4*N.coeffW L 4*N.coeffU L 4:=by ring
      _=1:=he
  · exact False.elim ((by decide : ¬ (5:Nat)<5) hi)
  · exact False.elim ((by decide : ¬ (6:Nat)<5) hi)
  · exact False.elim ((by decide : ¬ (7:Nat)<5) hi)
  · exact False.elim ((by decide : ¬ (8:Nat)<5) hi)
  · exact False.elim ((by decide : ¬ (9:Nat)<5) hi)
  · exact False.elim ((by decide : ¬ (10:Nat)<5) hi)

end TriangleNormal
#print axioms scalar_product_eq_one
#print axioms TriangleNormal.coeff_product_known
end M3TwoTriangle
