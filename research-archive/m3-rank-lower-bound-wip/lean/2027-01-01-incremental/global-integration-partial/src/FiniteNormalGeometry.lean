import OffDiagonalInfinite
import FiniteConductorGroups
import WeakPointCap

/-! Elementary consequence of finite projective rank-one normals:
at every nonzero physical row direction, the native test-space
evaluation has dimension at least two. This avoids projective
dimension arguments in the fixed-conic row-fibre proof. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K]

def frobNormalBank (E:Submodule K (MatThree K)) : Submodule K (MatThree K) where
  carrier:={T | ∀ C∈E,∑ i:Fin 3,∑ j:Fin 3,T i j*C i j=0}
  zero_mem':=by simp
  add_mem':=by
    intro A B ha hb C hC
    change ∑ i:Fin 3,∑ j:Fin 3,(A i j+B i j)*C i j=0
    simp [add_mul,Finset.sum_add_distrib,ha C hC,hb C hC]
  smul_mem':=by
    intro c A ha C hC
    change ∑ i:Fin 3,∑ j:Fin 3,(c*A i j)*C i j=0
    simp [mul_assoc,←Finset.mul_sum,ha C hC]

theorem outer_frobNormal_iff (E:Submodule K (MatThree K)) (u v:Fin 3→K) :
    Matrix.vecMulVec u v∈frobNormalBank E ↔
      ∀ C∈E,dotProduct u (C.mulVec v)=0 := by
  change (∀ C∈E,∑ i:Fin 3,∑ j:Fin 3,(u i*v j)*C i j=0)↔_
  have he (C:MatThree K):∑ i:Fin 3,∑ j:Fin 3,(u i*v j)*C i j=
      dotProduct u (C.mulVec v) := by
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
    congr 1
    funext i
    congr 1
    funext j
    ring
  simp only [he]

def commonRightLin (v:Fin 3→K) : (Fin 3→K)→ₗ[K] MatThree K where
  toFun u:=Matrix.vecMulVec u v
  map_add' u w:=by ext i j;simp [Matrix.vecMulVec_apply,add_mul]
  map_smul' c w:=by ext i j;simp [Matrix.vecMulVec_apply,mul_assoc]

theorem commonRightLin_injective (v:Fin 3→K) (hv:v≠0) :
    Function.Injective (commonRightLin v) := by
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hv
  intro u w he
  funext i
  exact mul_right_cancel₀ hj (congrFun (congrFun he i) j)

theorem common_right_two_normals_infinite
    (W:Submodule K (MatThree K)) (u w v:Fin 3→K)
    (hw:w≠0) (hv:v≠0) (hu:u∉K∙w)
    (huv:Matrix.vecMulVec u v∈W) (hwv:Matrix.vecMulVec w v∈W) :
    (rankOneLines W).Infinite := by
  classical
  obtain ⟨f,hfu,hfw⟩:=Submodule.exists_le_ker_of_notMem hu
  have hf0:f w=0:=LinearMap.mem_ker.mp (hfw (Submodule.mem_span_singleton_self w))
  let a:K→Fin 3→K:=fun t=>u+t • w
  have hfa(t:K):f (a t)=f u:=by simp [a,hf0]
  have ha(t:K):a t≠0 := by
    intro hz
    exact hfu (by rw [←hfa t,hz,map_zero])
  have hamem (t:K):Matrix.vecMulVec (a t) v∈W := by
    change commonRightLin v (u+t • w)∈W
    rw [map_add,map_smul]
    exact W.add_mem huv (W.smul_mem t hwv)
  let g:K→Submodule K (MatThree K):=fun t=>K∙Matrix.vecMulVec (a t) v
  have hgi:Function.Injective g := by
    intro t s he
    have he':K∙Matrix.vecMulVec (a t) v=K∙Matrix.vecMulVec (a s) v:=he
    have hmem:Matrix.vecMulVec (a s) v∈K∙Matrix.vecMulVec (a t) v :=
      he'.symm ▸ Submodule.mem_span_singleton_self (Matrix.vecMulVec (a s) v)
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hmem
    have hvec:c • a t=a s := by
      apply commonRightLin_injective v hv
      rw [map_smul]
      exact hc
    have hh:=congrArg f hvec
    rw [map_smul,hfa,hfa,smul_eq_mul] at hh
    have hc1:c=1 := mul_right_cancel₀ hfu (by simpa using hh)
    rw [hc1,one_smul] at hvec
    obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord hw
    have h' := congrFun hvec i
    change u i+t*w i=u i+s*w i at h'
    exact mul_right_cancel₀ hi (add_left_cancel h')
  apply (Set.infinite_range_of_injective hgi).mono
  rintro _ ⟨t,rfl⟩
  exact ⟨a t,v,ha t,hv,hamem t,rfl⟩

theorem finite_normal_eval_rank_ge_two
    (E:Submodule K (MatThree K)) (hfin:(rankOneLines (frobNormalBank E)).Finite)
    (v:Fin 3→K) (hv:v≠0) :
    2≤Module.finrank K (E.map (rightApply v)) := by
  classical
  by_contra hn
  let L:=E.map (rightApply v)
  let N:=laneAnnihilator L
  have hN:2≤Module.finrank K N := by
    have he:=laneAnnihilator_finrank L
    rw [Fintype.card_fin] at he
    change Module.finrank K N+Module.finrank K L=3 at he
    change ¬2≤Module.finrank K L at hn
    omega
  have hN0:N≠⊥ := by intro he;rw [he,finrank_bot] at hN;omega
  obtain ⟨w,hwN,hw⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hN0
  have hsub:¬N≤K∙w := by
    intro h
    have he:=Submodule.finrank_mono h
    rw [finrank_span_singleton hw] at he
    omega
  have hex:∃ u,u∈N ∧ u∉K∙w := by
    by_contra! h
    exact hsub h
  obtain ⟨u,huN,hu⟩:=hex
  have hnorm (x:Fin 3→K) (hx:x∈N):Matrix.vecMulVec x v∈frobNormalBank E := by
    apply (outer_frobNormal_iff E x v).mpr
    intro C hC
    have hL:C.mulVec v∈L:=⟨C,hC,rfl⟩
    exact (Submodule.mem_dualAnnihilator (dotLin x)).mp hx _ hL
  exact common_right_two_normals_infinite _ u w v hw hv hu (hnorm u huN) (hnorm w hwN) hfin

#print axioms outer_frobNormal_iff
#print axioms common_right_two_normals_infinite
#print axioms finite_normal_eval_rank_ge_two
end M3Integration
