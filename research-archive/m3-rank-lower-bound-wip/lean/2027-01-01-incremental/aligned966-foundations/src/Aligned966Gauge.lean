import TriangularGauge
import Aligned966AxisBase

noncomputable section
namespace M3Aligned966
open M3Weighted233 M3TwoTriangle M3Foundation
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "V3" => Fin 3→K

theorem diagonal_basis_independent (p q b₀ b₁ z:V3)
    (hz:z≠0) (h00:dotProduct p b₀=1) (h01:dotProduct p b₁=0)
    (h10:dotProduct q b₀=0) (h11:dotProduct q b₁=1)
    (hpz:dotProduct p z=0) (hqz:dotProduct q z=0):
    LinearIndependent K (![b₀,b₁,z]:Fin 3→V3):=by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hp:=congrArg (dotProduct p) hc
  have h0:c 0=0:=by
    simpa [Fin.sum_univ_succ,dotProduct_add,dotProduct_smul,smul_eq_mul,h00,h01,hpz] using hp
  have hq:=congrArg (dotProduct q) hc
  have h1:c 1=0:=by
    simpa [Fin.sum_univ_succ,dotProduct_add,dotProduct_smul,smul_eq_mul,h10,h11,hqz] using hq
  have h2:c 2 • z=0:=by simpa [Fin.sum_univ_succ,h0,h1] using hc
  have hz':c 2=0:=(smul_eq_zero.mp h2).resolve_right hz
  intro i
  fin_cases i <;> assumption

theorem diagonal_pair_gauge (p a:Fin 2→V3)
    (h00:dotProduct (p 0) (a 0)≠0) (h01:dotProduct (p 0) (a 1)=0)
    (h10:dotProduct (p 1) (a 0)=0) (h11:dotProduct (p 1) (a 1)≠0):
    ∃F:Frame3 K,∃d:Fin 2→K,(∀i,d i≠0)∧
      (∀i,F.M.mulVec (d i • a i)=eOld i)∧
      ∀i,Matrix.vecMul (p i) F.N=eOld i:=by
  classical
  let d:Fin 2→K:=![(dotProduct (p 0) (a 0))⁻¹,(dotProduct (p 1) (a 1))⁻¹]
  have hd:∀i,d i≠0:=by intro i;fin_cases i <;>simp [d,h00,h11]
  let b₀:=d 0 • a 0
  let b₁:=d 1 • a 1
  have h00':dotProduct (p 0) b₀=1:=by simp [b₀,d,dotProduct_smul,smul_eq_mul,h00]
  have h01':dotProduct (p 0) b₁=0:=by simp [b₁,d,dotProduct_smul,smul_eq_mul,h01]
  have h10':dotProduct (p 1) b₀=0:=by simp [b₀,d,dotProduct_smul,smul_eq_mul,h10]
  have h11':dotProduct (p 1) b₁=1:=by simp [b₁,d,dotProduct_smul,smul_eq_mul,h11]
  obtain ⟨z,hz,hpz,hqz⟩:=common_two_rows_kernel (p 0) (p 1)
  let c:Fin 3→V3:=![b₀,b₁,z]
  let X:=Frame3.ofCols c (diagonal_basis_independent (p 0) (p 1) b₀ b₁ z hz h00' h01' h10' h11' hpz hqz)
  refine ⟨X.symm,d,hd,?_,?_⟩
  · intro j
    have hc:X.M.col j.castSucc=d j • a j:=by fin_cases j <;>rfl
    change X.N.mulVec (d j • a j)=eOld j
    rw [←hc,frame_inverse_col]
    funext l
    simp [eOld,basisE,Pi.single_apply,eq_comm]
  · intro i
    change Matrix.vecMul (p i) X.M=eOld i
    funext j
    change dotProduct (p i) (c j)=eOld i j
    fin_cases i <;> fin_cases j <;> simp [eOld,Pi.single_apply,c,h00',h01',h10',h11',hpz,hqz]

#print axioms diagonal_basis_independent
#print axioms diagonal_pair_gauge
end M3Aligned966
