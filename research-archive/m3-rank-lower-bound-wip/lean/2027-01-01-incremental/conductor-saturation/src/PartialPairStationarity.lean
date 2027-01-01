import PartialFirstConductor
/-! Projectively separating two masks force any proportional partial
conductor representatives to come from a full conductor word. -/
namespace M3Conductor
variable {K I : Type*} [Field K] [Fintype I]

def MaskRatioGeneric (M:Submodule K (I→K)) (m n:I→K) : Prop :=
  ∀ i j,n i*m j=n j*m i→∀ v∈M,v i*m j=v j*m i

theorem proportional_partial_is_full (N M:Submodule K (I→K)) (m n d:I→K)
    (hm:∀ i,m i≠0) (hgen:MaskRatioGeneric M m n)
    (hd:d∈M3Foundation.partialFirstCond N m n) (c:K) (he:n*d=c•(m*d)) :
    d∈conductor N M := by
  by_cases hd0:d=0
  · simp [hd0]
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hd0
  have hratio (i:I) (hi:d i≠0) : n i=c*m i := by
    have hh:=congrFun he i
    change n i*d i=c*(m i*d i) at hh
    exact mul_right_cancel₀ hi (by simpa [mul_assoc] using hh)
  intro v hv
  let r:=v j/m j
  have hf:v*d=r•(m*d) := by
    funext i
    by_cases hz:d i=0
    · simp [Pi.mul_apply,Pi.smul_apply,hz]
    · have hni:=hratio i hz
      have hnj:=hratio j hj
      have hh:=hgen i j (by rw [hni,hnj];ring) v hv
      change v i*d i=(v j/m j)*(m i*d i)
      field_simp [hm j]
      first | exact hh | linear_combination d i*hh | linear_combination hh
  rw [hf]
  exact N.smul_mem r hd.1

#print axioms proportional_partial_is_full
end M3Conductor
