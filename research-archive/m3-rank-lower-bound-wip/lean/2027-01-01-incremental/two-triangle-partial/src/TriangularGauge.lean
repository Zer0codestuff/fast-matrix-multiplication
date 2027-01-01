import TwoTriangleAxes

/-! Any triangular two-row/two-column pairing matrix with its three
specified units admits the exact chart normalization. The third axis
is a nonzero common kernel vector; no division by 2 is used. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def triColStd (j:Fin 2):Vec3 K:=basisE (⟨j.val,by omega⟩:Fin 3)
def triRowStd : Fin 2→Vec3 K:=![![1,1,0],![0,1,0]]


@[simp] theorem triCol_zero:triColStd (K:=K) 0=![1,0,0]:=by
  funext i;fin_cases i <;>simp [triColStd,basisE]
@[simp] theorem triCol_one:triColStd (K:=K) 1=![0,1,0]:=by
  funext i;fin_cases i <;>simp [triColStd,basisE]
@[simp] theorem triRow_zero:triRowStd (K:=K) 0=![1,1,0]:=rfl
@[simp] theorem triRow_one:triRowStd (K:=K) 1=![0,1,0]:=rfl

theorem common_two_rows_kernel (p q:Vec3 K):
    ∃z:Vec3 K,z≠0∧dotProduct p z=0∧dotProduct q z=0:=by
  let M:Matrix (Fin 2) (Fin 3) K:=fun i=>![p,q] i
  let f:Vec3 K→ₗ[K](Fin 2→K):=M.mulVecLin
  have hr:=Submodule.finrank_le f.range
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hr
  have hk:=LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hk
  have hn:f.ker≠⊥:=by
    intro he;rw [he,finrank_bot] at hk
    omega
  obtain ⟨z,hz,hz0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hzero:f z=0:=LinearMap.mem_ker.mp hz
  have h0:=congrFun hzero (0:Fin 2)
  have h1:=congrFun hzero (1:Fin 2)
  change dotProduct p z=0 at h0
  change dotProduct q z=0 at h1
  exact ⟨z,hz0,h0,h1⟩

theorem triangular_basis_independent (p q b₀ b₁ z:Vec3 K)
    (hz:z≠0) (h00:dotProduct p b₀=1) (h01:dotProduct p b₁=1)
    (h10:dotProduct q b₀=0) (h11:dotProduct q b₁=1)
    (hpz:dotProduct p z=0) (hqz:dotProduct q z=0):
    LinearIndependent K (![b₀,b₁,z]:Fin 3→Vec3 K):=by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hq:=congrArg (dotProduct q) hc
  have h1:c 1=0:=by
    simpa [Fin.sum_univ_succ,dotProduct_add,dotProduct_smul,smul_eq_mul,h10,h11,hqz] using hq
  have hp:=congrArg (dotProduct p) hc
  have h0:c 0=0:=by
    simpa [Fin.sum_univ_succ,dotProduct_add,dotProduct_smul,smul_eq_mul,h00,h01,hpz,h1] using hp
  have h2:c 2 • z=0:=by
    simpa [Fin.sum_univ_succ,h0,h1] using hc
  have h2':c 2=0:=(smul_eq_zero.mp h2).resolve_right hz
  intro i
  fin_cases i <;> assumption

theorem triangular_pair_gauge (p a:Fin 2→Vec3 K)
    (h00:dotProduct (p 0) (a 0)≠0) (h01:dotProduct (p 0) (a 1)≠0)
    (h10:dotProduct (p 1) (a 0)=0) (h11:dotProduct (p 1) (a 1)≠0):
    ∃F:Frame3 K,∃d s:Fin 2→K,(∀i,d i≠0)∧(∀i,s i≠0)∧
      (∀i,F.M.mulVec (d i • a i)=triColStd i)∧
      ∀i,Matrix.vecMul (s i • p i) F.N=triRowStd i:=by
  classical
  let d:Fin 2→K:=![(dotProduct (p 0) (a 0))⁻¹,(dotProduct (p 0) (a 1))⁻¹]
  have hd:∀i,d i≠0:=by intro i;fin_cases i <;>simp [d,h00,h01]
  let s:Fin 2→K:=![1,(d 1*dotProduct (p 1) (a 1))⁻¹]
  have hs:∀i,s i≠0:=by
    intro i;fin_cases i
    · simp [s]
    · simpa [s] using inv_ne_zero (mul_ne_zero (hd 1) h11)
  let b₀:=d 0 • a 0
  let b₁:=d 1 • a 1
  let p₀:=s 0 • p 0
  let p₁:=s 1 • p 1
  have h00':dotProduct p₀ b₀=1:=by
    simp [p₀,b₀,s,d,smul_dotProduct,dotProduct_smul,smul_eq_mul,h00]
  have h01':dotProduct p₀ b₁=1:=by
    simp [p₀,b₁,s,d,smul_dotProduct,dotProduct_smul,smul_eq_mul,h01]
  have h10':dotProduct p₁ b₀=0:=by
    simp [p₁,b₀,smul_dotProduct,dotProduct_smul,smul_eq_mul,h10]
  have h11':dotProduct p₁ b₁=1:=by
    change dotProduct ((d 1*dotProduct (p 1) (a 1))⁻¹ • p 1) (d 1 • a 1)=1
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
    calc
      _ = (d 1 * dotProduct (p 1) (a 1))⁻¹ * (d 1 * dotProduct (p 1) (a 1)):=by ring
      _ = 1:=inv_mul_cancel₀ (mul_ne_zero (hd 1) h11)
  obtain ⟨z,hz,hpz,hqz⟩:=common_two_rows_kernel p₀ p₁
  let c:Fin 3→Vec3 K:=![b₀,b₁,z]
  let X:=Frame3.ofCols c (triangular_basis_independent p₀ p₁ b₀ b₁ z hz
    h00' h01' h10' h11' hpz hqz)
  refine ⟨X.symm,d,s,hd,hs,?_,?_⟩
  · intro j
    have hc:X.M.col (⟨j.val,by omega⟩:Fin 3)=d j • a j:=by
      fin_cases j <;>rfl
    change X.N.mulVec (d j • a j)=triColStd j
    rw [←hc,frame_inverse_col] <;>rfl
  · intro i
    change Matrix.vecMul (s i • p i) X.M=triRowStd i
    funext j
    change dotProduct (s i • p i) (c j)=triRowStd i j
    fin_cases i <;>fin_cases j
    · exact h00'
    · exact h01'
    · exact hpz
    · exact h10'
    · exact h11'
    · exact hqz

#print axioms common_two_rows_kernel
#print axioms triangular_basis_independent
#print axioms triangular_pair_gauge
end M3TwoTriangle
