import NormalFixedStationarySpace
/-! Generic normalized mask equality classes are physical projective
classes of the literal matrices, not artifacts of a chosen evaluation. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [Fintype I]

def evalCross (U:I→Matrix (Fin 3) (Fin 3) K) (eta:Fin 3→K) (i j:I):Prop:=
  ∀ a b,(U i).mulVec eta a*(U j).mulVec eta b=(U i).mulVec eta b*(U j).mulVec eta a

theorem normalized_maskForm_eq_iff_cross
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u₀:Fin 3→K)
    (h1:∀ i,T.maskLin eta u₀ i=1) (i j:I) :
    T.maskForm eta i=T.maskForm eta j↔evalCross T.U eta i j := by
  constructor
  · intro he
    have hv:(T.U i).mulVec eta=(T.U j).mulVec eta:=by
      funext a
      have hh:=LinearMap.congr_fun he (Pi.single a (1:K))
      change T.maskLin eta (Pi.single a 1) i=T.maskLin eta (Pi.single a 1) j at hh
      rw [T.maskLin_dot,T.maskLin_dot,single_dotProduct,single_dotProduct,one_mul,one_mul] at hh
      exact hh
    intro a b
    simpa [hv,mul_comm]
  · intro he
    have hv:(T.U i).mulVec eta=(T.U j).mulVec eta:=by
      have hi:dotProduct u₀ ((T.U i).mulVec eta)=1:=by rw [← T.maskLin_dot,h1]
      have hj:dotProduct u₀ ((T.U j).mulVec eta)=1:=by rw [← T.maskLin_dot,h1]
      funext b
      have hh:dotProduct u₀ ((T.U i).mulVec eta)*(T.U j).mulVec eta b=
          dotProduct u₀ ((T.U j).mulVec eta)*(T.U i).mulVec eta b:=by
        simp only [dotProduct,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a ha
        calc
          u₀ a*(T.U i).mulVec eta a*(T.U j).mulVec eta b=
            u₀ a*((T.U i).mulVec eta a*(T.U j).mulVec eta b):=mul_assoc _ _ _
          _=u₀ a*((T.U i).mulVec eta b*(T.U j).mulVec eta a):=by rw [he a b]
          _=u₀ a*(T.U j).mulVec eta a*(T.U i).mulVec eta b:=by ring
      rw [hi,hj,one_mul,one_mul] at hh
      exact hh.symm
    apply LinearMap.ext
    intro u
    change T.maskLin eta u i=T.maskLin eta u j
    rw [T.maskLin_dot,T.maskLin_dot,hv]

theorem evalCross_rescale_iff
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (c:I→K)
    (hc:∀ i,c i≠0) (i j:I):evalCross (T.rescaleU c).U eta i j↔evalCross T.U eta i j:=by
  constructor <;> intro h a b
  · have hh:=h a b
    change (((c i)⁻¹ • T.U i).mulVec eta) a*(((c j)⁻¹ • T.U j).mulVec eta) b=
      (((c i)⁻¹ • T.U i).mulVec eta) b*(((c j)⁻¹ • T.U j).mulVec eta) a at hh
    simp only [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul] at hh
    have hh':((c i)⁻¹*(c j)⁻¹)*((T.U i).mulVec eta a*(T.U j).mulVec eta b)=
      ((c i)⁻¹*(c j)⁻¹)*((T.U i).mulVec eta b*(T.U j).mulVec eta a):=by
      calc
        _=((c i)⁻¹*(T.U i).mulVec eta a)*((c j)⁻¹*(T.U j).mulVec eta b):=by ring
        _=((c i)⁻¹*(T.U i).mulVec eta b)*((c j)⁻¹*(T.U j).mulVec eta a):=hh
        _=_:=by ring
    exact mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (hc i)) (inv_ne_zero (hc j))) hh'
  · change (((c i)⁻¹ • T.U i).mulVec eta) a*(((c j)⁻¹ • T.U j).mulVec eta) b=
      (((c i)⁻¹ • T.U i).mulVec eta) b*(((c j)⁻¹ • T.U j).mulVec eta) a
    simp only [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
    calc
      _=((c i)⁻¹*(c j)⁻¹)*((T.U i).mulVec eta a*(T.U j).mulVec eta b):=by ring
      _=((c i)⁻¹*(c j)⁻¹)*((T.U i).mulVec eta b*(T.U j).mulVec eta a):=by rw [h a b]
      _=_:=by ring

theorem normalized_mask_class_fixed
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta theta u v:Fin 3→K)
    (c d:I→K) (hc:∀ i,c i≠0) (hd:∀ i,d i≠0)
    (h1:∀ i,(T.rescaleU c).maskLin eta u i=1)
    (h2:∀ i,(T.rescaleU d).maskLin theta v i=1)
    (hg1:MMRank.MatrixDirectionGeneric T.U eta) (hg2:MMRank.MatrixDirectionGeneric T.U theta) :
    ∀ i j,(T.rescaleU c).maskForm eta i=(T.rescaleU c).maskForm eta j↔
      (T.rescaleU d).maskForm theta i=(T.rescaleU d).maskForm theta j:=by
  intro i j
  rw [normalized_maskForm_eq_iff_cross _ _ _ h1,normalized_maskForm_eq_iff_cross _ _ _ h2,
    evalCross_rescale_iff T eta c hc,evalCross_rescale_iff T theta d hd]
  exact ⟨fun h=>hg1 i j h theta,fun h=>hg2 i j h eta⟩

theorem physical_stationary_fixed_under_rescale
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta theta u v:Fin 3→K)
    (c d:I→K) (hc:∀ i,c i≠0) (hd:∀ i,d i≠0)
    (h1:∀ i,(T.rescaleU c).maskLin eta u i=1)
    (h2:∀ i,(T.rescaleU d).maskLin theta v i=1)
    (hg1:MMRank.MatrixDirectionGeneric T.U eta) (hg2:MMRank.MatrixDirectionGeneric T.U theta)
    (hi1:Function.Injective (T.rescaleU c).gammaLin) (hi2:Function.Injective (T.rescaleU d).gammaLin)
    (hE1:(T.rescaleU c).conductorD eta=(T.rescaleU c).conductorE eta)
    (hE2:(T.rescaleU d).conductorD theta=(T.rescaleU d).conductorE theta) :
    (T.rescaleU c).physicalE eta=(T.rescaleU d).physicalE theta := by
  have hOne1:1∈(T.rescaleU c).maskSpace eta:=⟨u,funext h1⟩
  have hOne2:1∈(T.rescaleU d).maskSpace theta:=⟨v,funext h2⟩
  rw [physicalE_eq_classSpan _ _ hi1 hOne1 hE1,physicalE_eq_classSpan _ _ hi2 hOne2 hE2]
  apply physicalClassSpan_eq_of_class_and_zero
  · exact normalized_mask_class_fixed T eta theta u v c d hc hd h1 h2 hg1 hg2
  · intro C i
    simp only [MatrixTape.rescaleU_gamma,mul_eq_zero]
    simp [hc i,hd i]

#print axioms normalized_maskForm_eq_iff_cross
#print axioms evalCross_rescale_iff
#print axioms physical_stationary_fixed_under_rescale
end M3Foundation
