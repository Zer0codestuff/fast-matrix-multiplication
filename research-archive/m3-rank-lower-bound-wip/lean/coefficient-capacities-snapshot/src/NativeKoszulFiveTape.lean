import KoszulChartCertificate
import KoszulSplitSlack
/-! Native width-three Koszul map factors through the actual simple-term
wedge images, retaining the rank budget for both kernels. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def betaFive (T : MatrixTape K P Q S I) (i : I) :
    (Pair5→Matrix S Q K) →ₗ[K] (Pair5→K) where
  toFun B p := T.beta (B p) i
  map_add' B D := by funext p; exact congrFun (T.betaLin.map_add (B p) (D p)) i
  map_smul' a B := by funext p; exact congrFun (T.betaLin.map_smul a (B p)) i

def upFive (U : Matrix P Q K) : (Triple5→K) →ₗ[K] (Triple5→Matrix P Q K) where
  toFun x t := x t • U
  map_add' x y := by funext t; exact add_smul _ _ _
  map_smul' a x := by funext t; exact (smul_smul _ _ _).symm

def coeffFive (T : MatrixTape K P Q S I) (C : Fin 5→Matrix P S K) (i : I) : Fin 5→K :=
  fun j=>T.gamma (C j) i

def termKoszulFive (T : MatrixTape K P Q S I) (C : Fin 5→Matrix P S K) (i : I) :
    (Pair5→Matrix S Q K) →ₗ[K] (Triple5→Matrix P Q K) :=
  (upFive (T.U i)).comp ((wedgeTwoFive (coeffFive T C i)).comp (betaFive T i))

def nativeKoszulFive (C : Fin 5→Matrix P S K) :
    (Pair5→Matrix S Q K) →ₗ[K] (Triple5→Matrix P Q K) where
  toFun B t := C (tLo t)*B (tMH t)-C (tMid t)*B (tLH t)+C (tHi t)*B (tLM t)
  map_add' B D := by
    funext t
    simp only [Pi.add_apply,Matrix.mul_add]
    abel
  map_smul' a B := by
    funext t
    simp only [Pi.smul_apply,Matrix.mul_smul,smul_sub,smul_add]
    rfl

theorem nativeKoszulFive_sum {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (C : Fin 5→Matrix P S K) :
    (∑ i,termKoszulFive T C i)=nativeKoszulFive (Q:=Q) C := by
  apply LinearMap.ext
  intro B
  funext t
  simp only [LinearMap.sum_apply,Finset.sum_apply]
  change (∑ i,(T.gamma (C (tLo t)) i*T.beta (B (tMH t)) i-
    T.gamma (C (tMid t)) i*T.beta (B (tLH t)) i+
    T.gamma (C (tHi t)) i*T.beta (B (tLM t)) i) • T.U i)=_
  simp_rw [add_smul,sub_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_comm (T.gamma (C (tLo t)) _),mul_comm (T.gamma (C (tMid t)) _),
    mul_comm (T.gamma (C (tHi t)) _)]
  rw [h.mul_cycleCB,h.mul_cycleCB,h.mul_cycleCB]
  rfl

theorem nativeKoszulFive_support {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (C : Fin 5→Matrix P S K) (G : Finset I)
    (hz : ∀ i∉G,∀ j,T.gamma (C j) i=0) :
    (∑ i∈G,termKoszulFive T C i)=nativeKoszulFive (Q:=Q) C := by
  classical
  rw [← nativeKoszulFive_sum h]
  apply Finset.sum_subset (Finset.subset_univ G)
  intro i hi hnot
  apply LinearMap.ext
  intro B
  funext t
  change (T.gamma (C (tLo t)) i*T.beta (B (tMH t)) i-
    T.gamma (C (tMid t)) i*T.beta (B (tLH t)) i+
    T.gamma (C (tHi t)) i*T.beta (B (tLM t)) i) • T.U i=0
  simp [hz i hnot]

abbrev KoszulMiddle (T : MatrixTape K P Q S I) (C : Fin 5→Matrix P S K) (G : Finset I) :=
  ∀ i : ↥G, (wedgeTwoFive (coeffFive T C i)).range

def nativeKoszulFive_F (T : MatrixTape K P Q S I) (C : Fin 5→Matrix P S K) (G : Finset I) :
    (Pair5→Matrix S Q K) →ₗ[K] KoszulMiddle T C G where
  toFun B i := ⟨wedgeTwoFive (coeffFive T C i) (betaFive T i B),⟨_,rfl⟩⟩
  map_add' B D := by funext i; apply Subtype.ext; simp
  map_smul' a B := by funext i; apply Subtype.ext; simp

def nativeKoszulFive_G (T : MatrixTape K P Q S I) (C : Fin 5→Matrix P S K) (G : Finset I) :
    KoszulMiddle T C G →ₗ[K] (Triple5→Matrix P Q K) where
  toFun x t := ∑ i : ↥G,(x i).val t • T.U i
  map_add' x y := by
    funext t
    simp only [Pi.add_apply,Submodule.coe_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    funext t
    simp only [Pi.smul_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,← smul_smul,Finset.smul_sum,RingHom.id_apply]

theorem nativeKoszulFive_split {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (C : Fin 5→Matrix P S K) (G : Finset I)
    (hz : ∀ i∉G,∀ j,T.gamma (C j) i=0) :
    (nativeKoszulFive_G T C G).comp (nativeKoszulFive_F T C G)=nativeKoszulFive (Q:=Q) C := by
  classical
  rw [← nativeKoszulFive_support h C G hz]
  apply LinearMap.ext
  intro B
  funext t
  simp only [LinearMap.sum_apply,Finset.sum_apply]
  change (∑ i : ↥G,termKoszulFive T C i B t)=∑ i∈G,termKoszulFive T C i B t
  exact Finset.sum_attach G (fun i=>termKoszulFive T C i B t)

theorem koszulMiddle_finrank (T : MatrixTape K P Q S I) (C : Fin 5→Matrix P S K) (G : Finset I) :
    Module.finrank K (KoszulMiddle T C G)≤6*G.card := by
  unfold KoszulMiddle
  rw [Module.finrank_pi_fintype]
  calc
    _≤∑ _i : ↥G,6 := Finset.sum_le_sum (fun i hi=>wedgeTwoFive_rank_le _)
    _=6*G.card := by simp [Nat.mul_comm]

theorem nativeKoszulFive_two_kernel_budget {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (C : Fin 5→Matrix P S K) (G : Finset I) (hz : ∀ i∉G,∀ j,T.gamma (C j) i=0) :
    let F:=nativeKoszulFive_F T C G
    let L:=nativeKoszulFive_G T C G
    let H:=nativeKoszulFive (Q:=Q) C
    Module.finrank K (H.ker.map F)+
    Module.finrank K ((F.dualMap.comp L.dualMap).ker.map L.dualMap)+
    Module.finrank K H.range≤6*G.card := by
  dsimp only
  have hh := split_kernel_rank_budget (nativeKoszulFive_F T C G) (nativeKoszulFive_G T C G)
  rw [nativeKoszulFive_split h C G hz] at hh
  exact hh.trans (koszulMiddle_finrank T C G)

#print axioms nativeKoszulFive_sum
#print axioms nativeKoszulFive_split
#print axioms nativeKoszulFive_two_kernel_budget
end M3Native
