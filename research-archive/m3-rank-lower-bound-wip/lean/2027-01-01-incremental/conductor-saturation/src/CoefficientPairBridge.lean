import CoefficientGaugeRank
import CornerBlockRank
/-! Product-index coefficient Kronecker arrays and native two-block
linear maps represent exactly the same rank and pure input tests. -/
open scoped BigOperators Matrix Kronecker
namespace M3Foundation
open Module
variable {K J:Type*} [Field K] [Fintype J]

def binaryPairEquiv : ((Fin 2×Fin 3)→K)≃ₗ[K]((Fin 3→K)×(Fin 3→K)) where
  toFun x:=(fun p=>x (0,p),fun p=>x (1,p))
  invFun x i:=if i.1=0 then x.1 i.2 else x.2 i.2
  left_inv x:=by funext i;obtain ⟨j,p⟩:=i;fin_cases j <;> simp
  right_inv x:=by apply Prod.ext <;> funext p <;> simp
  map_add' x y:=rfl
  map_smul' c x:=rfl

def coefficientBlockEntry (E:J→BinMat K) (P:J→PhysicalMat K) (i j:Fin 2) : PhysicalMat K:=
  ∑ k,E k i j • P k

theorem coefficientFlatten_entry (E:J→BinMat K) (P:J→PhysicalMat K)
    (i j:Fin 2) (s p:Fin 3) :
    coefficientFlatten E P (i,s) (j,p)=coefficientBlockEntry E P i j s p:=by
  simp [coefficientFlatten,coefficientBlockEntry,Matrix.sum_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]

theorem coefficientFlatten_mulVec_component (E:J→BinMat K) (P:J→PhysicalMat K)
    (x:((Fin 2×Fin 3)→K)) (i:Fin 2) (s:Fin 3) :
    (coefficientFlatten E P).mulVec x (i,s)=
      (coefficientBlockEntry E P i 0).mulVec (fun p=>x (0,p)) s+
      (coefficientBlockEntry E P i 1).mulVec (fun p=>x (1,p)) s:=by
  change (∑ k:(Fin 2×Fin 3),coefficientFlatten E P (i,s) k*x k)=_
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp_rw [coefficientFlatten_entry]
  rfl

theorem coefficientFlatten_pair (E:J→BinMat K) (P:J→PhysicalMat K)
    (x:((Fin 2×Fin 3)→K)) :
    binaryPairEquiv ((coefficientFlatten E P).mulVec x)=
      pairBlock (coefficientBlockEntry E P 0 0).mulVecLin
        (coefficientBlockEntry E P 0 1).mulVecLin
        (coefficientBlockEntry E P 1 0).mulVecLin
        (coefficientBlockEntry E P 1 1).mulVecLin (binaryPairEquiv x) := by
  apply Prod.ext
  · funext s
    exact coefficientFlatten_mulVec_component E P x 0 s
  · funext s
    exact coefficientFlatten_mulVec_component E P x 1 s

theorem coefficientFlatten_rank_pair (E:J→BinMat K) (P:J→PhysicalMat K) :
    (coefficientFlatten E P).rank=
      Module.finrank K (pairBlock (coefficientBlockEntry E P 0 0).mulVecLin
        (coefficientBlockEntry E P 0 1).mulVecLin
        (coefficientBlockEntry E P 1 0).mulVecLin
        (coefficientBlockEntry E P 1 1).mulVecLin).range := by
  let F:=(coefficientFlatten E P).mulVecLin
  let G:=pairBlock (coefficientBlockEntry E P 0 0).mulVecLin
        (coefficientBlockEntry E P 0 1).mulVecLin
        (coefficientBlockEntry E P 1 0).mulVecLin
        (coefficientBlockEntry E P 1 1).mulVecLin
  have he:F.range.map binaryPairEquiv.toLinearMap=G.range:=by
    apply le_antisymm
    · rintro w ⟨y,⟨x,rfl⟩,rfl⟩
      exact ⟨binaryPairEquiv x,(coefficientFlatten_pair E P x).symm⟩
    · rintro w ⟨x,rfl⟩
      let y:=binaryPairEquiv.symm x
      refine ⟨F y,⟨y,rfl⟩,?_⟩
      change binaryPairEquiv ((coefficientFlatten E P).mulVec y)=G x
      rw [coefficientFlatten_pair]
      congr
  rw [←Matrix.finrank_range_mulVecLin]
  change Module.finrank K F.range=Module.finrank K G.range
  rw [←he]
  exact (Submodule.equivMapOfInjective _ binaryPairEquiv.injective _).finrank_eq

def pureCoefficientInput (z:Fin 2→K) (u:Fin 3→K) : (Fin 2×Fin 3)→K:=fun i=>z i.1*u i.2

theorem binaryPairEquiv_pure (z:Fin 2→K) (u:Fin 3→K) :
    binaryPairEquiv (pureCoefficientInput z u)=(z 0•u,z 1•u):=rfl

def CoefficientZeroFree (E:J→BinMat K) (P:J→PhysicalMat K) : Prop :=
  ∀ z:Fin 2→K,∀ u:Fin 3→K,z≠0→u≠0→(coefficientFlatten E P).mulVec (pureCoefficientInput z u)≠0

theorem coefficientGauge_pure (G:BinMat K) (z:Fin 2→K) (u:Fin 3→K) :
    (coefficientGauge G).mulVec (pureCoefficientInput z u)=pureCoefficientInput (G.mulVec z) u := by
  funext i
  obtain ⟨k,s⟩:=i
  change (∑ j:(Fin 2×Fin 3),coefficientGauge G (k,s) j*(z j.1*u j.2))=(G.mulVec z) k*u s
  rw [Fintype.sum_prod_type]
  simp only [coefficientGauge,Matrix.kroneckerMap_apply]
  have hs (j:Fin 2):(∑ p:Fin 3,G k j*(1:PhysicalMat K) s p*(z j*u p))=G k j*z j*u s:=by
    calc
      _=∑ p:Fin 3,if s=p then G k j*z j*u p else 0:=by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases he:s=p <;> simp [Matrix.one_apply,he] <;> ring
      _=G k j*z j*u s:=by simp
  simp_rw [hs]
  rw [←Finset.sum_mul]
  rfl

theorem coefficientGauge_zeroFree (E:J→BinMat K) (P:J→PhysicalMat K)
    (G H:BinMat K) (hG:G.det≠0) (hH:H.det≠0) (hz:CoefficientZeroFree E P) :
    CoefficientZeroFree (fun j=>G*E j*H) P := by
  intro z u hz0 hu0 he
  rw [coefficientFlatten_gauge,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,coefficientGauge_pure H] at he
  have hGinj:=Matrix.mulVec_injective_of_det_ne_zero (coefficientGauge_det_ne_zero G hG)
  have he0:=hGinj (he.trans (Matrix.mulVec_zero _).symm)
  have hHz:(H.mulVec z)≠0:=by
    intro he
    exact hz0 (Matrix.mulVec_injective_of_det_ne_zero hH (he.trans (Matrix.mulVec_zero _).symm))
  exact hz (H.mulVec z) u hHz hu0 he0

theorem coefficientMissingCorner_rank (E:J→BinMat K) (P:J→PhysicalMat K)
    (hcorner:∀ j,E j 1 1=0) (hz:CoefficientZeroFree E P) :
    (coefficientFlatten E P).rank=(coefficientFlatten (fun j=>(E j).transpose) P).rank := by
  let A:=(coefficientBlockEntry E P 0 0).mulVecLin
  let B:=(coefficientBlockEntry E P 0 1).mulVecLin
  let C:=(coefficientBlockEntry E P 1 0).mulVecLin
  have hD:coefficientBlockEntry E P 1 1=0:=by simp [coefficientBlockEntry,hcorner]
  have hBinj:Function.Injective B:=LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff B.ker).mpr (fun u hu=>by
    by_contra hn
    let z:Fin 2→K:=Pi.single 1 1
    have hz0:z≠0:=by simp [z]
    apply hz z u hz0 hn
    apply binaryPairEquiv.injective
    rw [coefficientFlatten_pair,binaryPairEquiv_pure]
    change pairBlock A B C (coefficientBlockEntry E P 1 1).mulVecLin (z 0•u,z 1•u)=0
    rw [hD]
    change (A (z 0•u)+B (z 1•u),C (z 0•u)+((0:PhysicalMat K).mulVecLin) (z 1•u))=0
    have he:B u=0:=hu
    simp [z,he,Pi.single_apply]))
  have hB:Function.Bijective B:=⟨hBinj,(LinearMap.injective_iff_surjective (f:=B)).mp hBinj⟩
  have hcornerRank:=pairBlock_corner_rank A B C hB
  have htrans (i j:Fin 2):coefficientBlockEntry (fun k=>(E k).transpose) P i j=coefficientBlockEntry E P j i:=rfl
  rw [coefficientFlatten_rank_pair,coefficientFlatten_rank_pair,htrans,htrans,htrans,htrans,hD]
  have hZ:(0:PhysicalMat K).mulVecLin=0:=by ext x s;simp
  rw [hZ]
  change Module.finrank K (pairBlock A B C 0).range=Module.finrank K (pairBlock A C B 0).range
  exact hcornerRank.1.trans hcornerRank.2.symm

#print axioms coefficientFlatten_rank_pair
#print axioms coefficientGauge_zeroFree
#print axioms coefficientMissingCorner_rank
end M3Foundation
