import NativePartialPair
import PartialPairRankOne
/-! Native stationary first-conductor line: the normalized word is the
literal trace of a rank-one test and a mask-linear character. Every
proportional partial pair comes from that unique line. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor Module
variable {K I:Type*} [Field K] [Fintype I]

structure StationaryWordData (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) where
  a : Fin 3→K
  s : Fin 3→K
  ha : a≠0
  hs : s≠0
  line : T.conductorD eta=K∙T.gamma (Matrix.vecMulVec a s)
  station : ∀ u i,T.maskLin eta u i*T.gamma (Matrix.vecMulVec a s) i=
    dotProduct u a*T.gamma (Matrix.vecMulVec a s) i

namespace StationaryWordData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

def test (S:StationaryWordData T eta) : Matrix (Fin 3) (Fin 3) K:=Matrix.vecMulVec S.a S.s

def word (S:StationaryWordData T eta) : I→K:=T.gamma S.test

theorem word_mem (S:StationaryWordData T eta) : S.word∈T.conductorD eta := by
  rw [S.line]
  exact Submodule.mem_span_singleton_self _

theorem test_nonzero (S:StationaryWordData T eta) : S.test≠0 := by
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord S.ha
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord S.hs
  intro he
  exact mul_ne_zero hp hq (congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M p q) he)

theorem word_nonzero (S:StationaryWordData T eta) (h:T.BrentExact):S.word≠0 := by
  intro he
  apply S.test_nonzero
  exact h.gammaLin_injective (by change S.word=T.gammaLin 0;rw [he,map_zero])

theorem mask_scalar_nonzero (S:StationaryWordData T eta) (h:T.BrentExact) (u:Fin 3→K)
    (hm:∀ i,T.maskLin eta u i≠0) : dotProduct u S.a≠0 := by
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord (S.word_nonzero h)
  intro he
  have hh:=S.station u i
  change T.maskLin eta u i*S.word i=dotProduct u S.a*S.word i at hh
  rw [he,zero_mul] at hh
  exact mul_ne_zero (hm i) hi hh

def pairWord (S:StationaryWordData T eta) (u v:Fin 3→K) :
    partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v) :=
  ⟨S.word, S.word_mem _ ⟨u,rfl⟩,S.word_mem _ ⟨v,rfl⟩⟩

theorem partialRep_station0 (S:StationaryWordData T eta) (h:T.BrentExact) (u v:Fin 3→K) :
    h.partialRepLin (partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v)) (T.maskLin eta u) (fun d hd=>hd.1) (S.pairWord u v)=dotProduct u S.a•S.test := by
  apply h.gammaLin_injective
  rw [map_smul]
  have he:=h.partialRepLin_gamma (partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v)) (T.maskLin eta u) (fun d hd=>hd.1) (S.pairWord u v)
  exact he.trans (funext (S.station u))

theorem partialRep_station1 (S:StationaryWordData T eta) (h:T.BrentExact) (u v:Fin 3→K) :
    h.partialRepLin (partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v)) (T.maskLin eta v) (fun d hd=>hd.2) (S.pairWord u v)=dotProduct v S.a•S.test := by
  apply h.gammaLin_injective
  rw [map_smul]
  have he:=h.partialRepLin_gamma (partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v)) (T.maskLin eta v) (fun d hd=>hd.2) (S.pairWord u v)
  exact he.trans (funext (S.station v))

theorem station_pair_prop (S:StationaryWordData T eta) (h:T.BrentExact) (u v:Fin 3→K)
    (hm:∀ i,T.maskLin eta u i≠0) (p:Fin 3) :
    (h.nativePairRep eta u v (S.pairWord u v) p).val=
      (dotProduct u S.a*S.a p)•(S.s,(dotProduct v S.a/dotProduct u S.a)•S.s) := by
  rw [h.nativePairRep_apply,S.partialRep_station0,S.partialRep_station1]
  apply Prod.ext
  · funext j
    change dotProduct u S.a*(S.a p*S.s j)=(dotProduct u S.a*S.a p)*S.s j
    ring
  · funext j
    change dotProduct v S.a*(S.a p*S.s j)=(dotProduct u S.a*S.a p)*(dotProduct v S.a/dotProduct u S.a*S.s j)
    field_simp [S.mask_scalar_nonzero h u hm] <;> ring

theorem station_row_pair_mem (S:StationaryWordData T eta) (h:T.BrentExact) (u v:Fin 3→K)
    (hm:∀ i,T.maskLin eta u i≠0) :
    (S.s,(dotProduct v S.a/dotProduct u S.a)•S.s)∈rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v) := by
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord S.ha
  have hh:=(h.nativePairRep eta u v (S.pairWord u v) p).property
  rw [S.station_pair_prop h u v hm p] at hh
  have hh':=(rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)).smul_mem
    ((dotProduct u S.a*S.a p)⁻¹) hh
  rwa [smul_smul,inv_mul_cancel₀ (mul_ne_zero (S.mask_scalar_nonzero h u hm) hp),one_smul] at hh'

theorem proportional_native_pair_mem_station_line (S:StationaryWordData T eta) (h:T.BrentExact) (u v:Fin 3→K)
    (hm:∀ i,T.maskLin eta u i≠0) (hg:MaskRatioGeneric (T.maskSpace eta) (T.maskLin eta u) (T.maskLin eta v))
    (x:Fin 3→ rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v))
    (hx:x∈(h.nativePairRep eta u v).range)
    (hp:(∀ p,(x p).val.1=0)∨∃ c:K,∀ p,(x p).val.2=c•(x p).val.1) :
    x∈K∙(h.nativePairRep eta u v (S.pairWord u v)) := by
  obtain ⟨d,rfl⟩:=hx
  let D:=partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v)
  let C0:=h.partialRepLin D _ (fun d hd=>hd.1)
  let C1:=h.partialRepLin D _ (fun d hd=>hd.2)
  have hd:d.val∈T.conductorD eta := by
    rcases hp with hp|⟨c,hc⟩
    · have hC:C0 d=0 := by ext p s;exact congrFun (hp p) s
      have hh:=h.partialRepLin_gamma D (T.maskLin eta u) (fun d hd=>hd.1) d
      change T.gammaLin (C0 d)=T.maskLin eta u*d.val at hh
      rw [hC,map_zero] at hh
      have hd0:d.val=0 := diagMul_injective_of_full_support (T.maskLin eta u) hm (by change T.maskLin eta u*d.val=T.maskLin eta u*0;rw [←hh,mul_zero])
      rw [hd0];exact Submodule.zero_mem _
    · have hC:C1 d=c•C0 d := by ext p s;exact congrFun (hc p) s
      have hh:=congrArg T.gammaLin hC
      rw [map_smul] at hh
      rw [show T.gammaLin (C1 d)=T.maskLin eta v*d.val from h.partialRepLin_gamma D (T.maskLin eta v) (fun d hd=>hd.2) d,
        show T.gammaLin (C0 d)=T.maskLin eta u*d.val from h.partialRepLin_gamma D (T.maskLin eta u) (fun d hd=>hd.1) d] at hh
      exact proportional_partial_is_full T.testCode (T.maskSpace eta) _ _ d.val hm hg d.property c hh
  rw [S.line] at hd
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hd
  have he:d=c•S.pairWord u v:=Subtype.ext hc.symm
  rw [he,map_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

#print axioms StationaryWordData.station_row_pair_mem
#print axioms StationaryWordData.proportional_native_pair_mem_station_line
end StationaryWordData
end M3Foundation
