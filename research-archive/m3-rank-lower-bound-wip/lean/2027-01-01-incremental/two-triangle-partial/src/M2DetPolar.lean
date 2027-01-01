import M2NativeTiny

/-! Nondegenerate determinant polar form on Mat₂ (including
characteristic two). Any independent mutually polar-orthogonal
isotropic families have at most two members. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K J:Type*} [Field K] [Fintype J] [DecidableEq J]

def m2DetPolar (A B:Mat2 K):K:=A 0 0*B 1 1+A 1 1*B 0 0-A 0 1*B 1 0-A 1 0*B 0 1

def m2PolarLin:Mat2 K→ₗ[K]Module.Dual K (Mat2 K) where
  toFun A:=
    {toFun:=m2DetPolar A
     map_add':=by intro B C;simp [m2DetPolar,Matrix.add_apply] <;>ring
     map_smul':=by intro t B;simp [m2DetPolar,Matrix.smul_apply,smul_eq_mul] <;>ring}
  map_add':=by
    intro A B
    apply LinearMap.ext
    intro C
    change m2DetPolar (A+B) C=m2DetPolar A C+m2DetPolar B C
    simp [m2DetPolar,Matrix.add_apply] <;>ring
  map_smul':=by
    intro t A
    apply LinearMap.ext
    intro C
    change m2DetPolar (t • A) C=t*m2DetPolar A C
    simp [m2DetPolar,Matrix.smul_apply,smul_eq_mul] <;>ring

theorem m2PolarLin_inj:Function.Injective (m2PolarLin (K:=K)):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro A hA
  have h00:=LinearMap.congr_fun hA (!![0,0;0,1]:Mat2 K)
  have h11:=LinearMap.congr_fun hA (!![1,0;0,0]:Mat2 K)
  have h01:=LinearMap.congr_fun hA (!![0,0;1,0]:Mat2 K)
  have h10:=LinearMap.congr_fun hA (!![0,1;0,0]:Mat2 K)
  change m2DetPolar A (!![0,0;0,1]:Mat2 K)=0 at h00
  change m2DetPolar A (!![1,0;0,0]:Mat2 K)=0 at h11
  change m2DetPolar A (!![0,0;1,0]:Mat2 K)=0 at h01
  change m2DetPolar A (!![0,1;0,0]:Mat2 K)=0 at h10
  ext i j;fin_cases i <;>fin_cases j <;>simp [m2DetPolar] at h00 h11 h01 h10 ⊢ <;>assumption

theorem m2_det_polar_pair (A B:Mat2 K) (t:K):
    (A-t • B).det=A.det+t^2*B.det-t*m2DetPolar A B:=by
  simp [Matrix.det_fin_two,m2DetPolar,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem m2_polar_of_three_det_zero (A B:Mat2 K) (t:K) (ht:t≠0)
    (hA:A.det=0) (hB:B.det=0) (hAB:(A-t • B).det=0):m2DetPolar A B=0:=by
  have he:=m2_det_polar_pair A B t
  rw [hA,hB,hAB,mul_zero,zero_add,zero_sub] at he
  have he': t*m2DetPolar A B=0:=neg_eq_zero.mp he.symm
  exact (mul_eq_zero.mp he').resolve_left ht

theorem m2_polar_self (A:Mat2 K) (hA:A.det=0):m2DetPolar A A=0:=by
  rw [Matrix.det_fin_two] at hA
  unfold m2DetPolar
  linear_combination 2*hA

theorem m2_polar_card (A:J→Mat2 K) (G:Finset J)
    (hli:LinearIndependent K (fun i:{i // i∈G}=>A i.val))
    (hp:∀i∈G,∀j∈G,m2DetPolar (A i) (A j)=0):G.card≤2:=by
  classical
  let E:=Submodule.span K (Set.range (fun i:{i // i∈G}=>A i.val))
  have hE:Module.finrank K E=G.card:=by rw [show E=Submodule.span K (Set.range (fun i:{i // i∈G}=>A i.val)) from rfl,finrank_span_eq_card hli,Fintype.card_coe]
  have hle:E.map (m2PolarLin (K:=K))≤E.dualAnnihilator:=by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro M ⟨i,rfl⟩
    change m2PolarLin (A i.val)∈E.dualAnnihilator
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro B hB
    have hz:E≤(m2PolarLin (A i.val)).ker:=by
      apply Submodule.span_le.mpr
      rintro N ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (hp i.val i.property j.val j.property)
    exact LinearMap.mem_ker.mp (hz hB)
  have hd:=Submodule.finrank_mono hle
  rw [←(Submodule.equivMapOfInjective _ m2PolarLin_inj E).finrank_eq] at hd
  have hs:=Subspace.finrank_add_finrank_dualAnnihilator_eq E
  rw [Module.finrank_matrix,Module.finrank_self,Fintype.card_fin,mul_one] at hs
  omega

#print axioms m2PolarLin_inj
#print axioms m2_polar_of_three_det_zero
#print axioms m2_polar_card
end M3TwoTriangle
