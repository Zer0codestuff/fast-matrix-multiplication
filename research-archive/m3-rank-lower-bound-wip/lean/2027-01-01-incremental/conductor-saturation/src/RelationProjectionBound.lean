import ResponseRelationCancellation
import TwoDimBank
/-! In a three-input independent mask chain, set the middle coordinate
to zero. The two relation projections then contain a direct product
of the endpoint row-evaluation ranges modulo the inactive eta kernel. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native
variable {K:Type*} [Field K]

def rowPairFirst (L:Submodule K ((Fin 3→K)×(Fin 3→K))) : L→ₗ[K](Fin 3→K):=
  (LinearMap.fst K (Fin 3→K) (Fin 3→K)).comp L.subtype
def rowPairSecond (L:Submodule K ((Fin 3→K)×(Fin 3→K))) : L→ₗ[K](Fin 3→K):=
  (LinearMap.snd K (Fin 3→K) (Fin 3→K)).comp L.subtype

theorem responseRelationRow_two (L:Submodule K ((Fin 3→K)×(Fin 3→K))) (u v a b:Fin 3→K) (w z:L) :
    responseRelationRow L u v (fun p=>a p•w+b p•z) =
      dotProduct v a•w.val.1+dotProduct v b•z.val.1-
        (dotProduct u a•w.val.2+dotProduct u b•z.val.2) := by
  funext j
  change (∑ p:Fin 3,(v p*(a p*w.val.1 j+b p*z.val.1 j)-
       u p*(a p*w.val.2 j+b p*z.val.2 j)))=_
  simp only [dotProduct,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem two_relation_endpoint_rank
    (L:Submodule K ((Fin 3→K)×(Fin 3→K))) (H:Submodule K (Fin 3→K))
    (u0 u1 u2:Fin 3→K) (hU:LinearIndependent K (![u0,u1,u2]:Fin 3→Fin 3→K)) :
    Module.finrank K (H.mkQ.comp (rowPairFirst L)).range+
      Module.finrank K (H.mkQ.comp (rowPairSecond L)).range≤
      Module.finrank K (((H.mkQ.comp (responseRelationRow L u0 u1)).prod
      (H.mkQ.comp (responseRelationRow L u1 u2))).range) := by
  obtain ⟨f,hf⟩:=linear_interpolate (Y:=K) hU (![1,0,0]:Fin 3→K)
  obtain ⟨g,hg⟩:=linear_interpolate (Y:=K) hU (![0,0,1]:Fin 3→K)
  obtain ⟨a,ha⟩:=dotLin_surjective f
  obtain ⟨b,hb⟩:=dotLin_surjective g
  have ha0:dotProduct u0 a=1:=by rw [dotProduct_comm];exact (LinearMap.congr_fun ha u0).trans (hf 0)
  have ha1:dotProduct u1 a=0:=by rw [dotProduct_comm];exact (LinearMap.congr_fun ha u1).trans (hf 1)
  have ha2:dotProduct u2 a=0:=by rw [dotProduct_comm];exact (LinearMap.congr_fun ha u2).trans (hf 2)
  have hb0:dotProduct u0 b=0:=by rw [dotProduct_comm];exact (LinearMap.congr_fun hb u0).trans (hg 0)
  have hb1:dotProduct u1 b=0:=by rw [dotProduct_comm];exact (LinearMap.congr_fun hb u1).trans (hg 1)
  have hb2:dotProduct u2 b=1:=by rw [dotProduct_comm];exact (LinearMap.congr_fun hb u2).trans (hg 2)
  let A:=H.mkQ.comp (rowPairFirst L)
  let B:=H.mkQ.comp (rowPairSecond L)
  let F:= (H.mkQ.comp (responseRelationRow L u0 u1)).prod (H.mkQ.comp (responseRelationRow L u1 u2))
  have hle:B.range.prod A.range≤F.range:=by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨w,rfl⟩:=hx
    obtain ⟨z,rfl⟩:=hy
    refine ⟨fun p=>a p•(-w)+b p•z,?_⟩
    apply Prod.ext
    · change H.mkQ (responseRelationRow L u0 u1 (fun p=>a p•(-w)+b p•z))=B w
      rw [responseRelationRow_two,ha1,hb1,ha0,hb0]
      simp [B,rowPairSecond]
    · change H.mkQ (responseRelationRow L u1 u2 (fun p=>a p•(-w)+b p•z))=A z
      rw [responseRelationRow_two,ha2,hb2,ha1,hb1]
      simp [A,rowPairFirst]
  have hdim:=Submodule.finrank_mono hle
  rw [(Submodule.prodEquiv B.range A.range).finrank_eq,Module.finrank_prod] at hdim
  change Module.finrank K A.range+Module.finrank K B.range≤Module.finrank K F.range
  omega

#print axioms responseRelationRow_two
#print axioms two_relation_endpoint_rank
end M3Foundation
