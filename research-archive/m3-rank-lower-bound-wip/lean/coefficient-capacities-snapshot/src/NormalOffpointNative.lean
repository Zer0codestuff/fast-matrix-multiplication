import NativeSixRectangular
import LiteralWeakCaps
import NormalDoubleComplement
/-! The final offpoint test in a full original tape: if at most six
literal V factors fail the column-at-y line condition, the two-native
restriction forces six W factors on one physical column line. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem normal_offpoint_native_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (y u:Fin 3→K) (hy:y≠0) (hu:u≠0) (G:Finset I) (hG:G.card≤6)
    (hV:∀ i∉G,(T.V i).mulVec y∈K∙u):False:=by
  classical
  let E:Submodule K (Matrix (Fin 3) (Fin 3) K):=(dotLin u).ker.map (outerColumnLin (P:=Fin 3) y)
  have hInject:Function.Injective (outerColumnLin (P:=Fin 3) y):=by
    obtain ⟨p,hp⟩:=exists_nonzero_coord hy
    intro x z he
    funext j
    have hh:=congrFun (congrFun he p) j
    exact mul_left_cancel₀ hp hh
  have hE2:Module.finrank K E=2:=by
    rw [← normal_perp_dim_two u hu]
    exact (Submodule.equivMapOfInjective _ hInject ((dotLin u).ker)).finrank_eq.symm
  have hE:supported T.rotate.rotate G E:=by
    intro B hB i hi
    obtain ⟨q,hq,rfl⟩:=hB
    change traceLinearMap (Matrix.vecMulVec y q) (T.V i)=0
    rw [traceNormal_outer_eval]
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hV i hi)
    rw [← hc,dotProduct_smul,dotProduct_comm q u]
    have hz:dotProduct u q=0:=LinearMap.mem_ker.mp hq
    rw [hz,smul_zero]
  have hG6:=native_two_support h.rotate.rotate G E hE (by omega)
  have hG6':6≤G.card:=by simpa using hG6
  have hW:∀ i∈G,T.W i∈normalColumnBank y:=by
    intro i hi
    apply matrix_mem_normalColumnBank_of_columns y hy
    intro p
    by_contra hn
    obtain ⟨f,hf,hann⟩:=Submodule.exists_le_ker_of_notMem hn
    obtain ⟨s,hs⟩:=dotLin_surjective f
    have hsy:dotProduct s y=0:=by
      change dotLin s y=0
      rw [hs]
      exact LinearMap.mem_ker.mp (hann (Submodule.mem_span_singleton_self _))
    have hsp:leftApply s (T.W i) p≠0:=by
      intro hz
      apply hf
      rw [← hs]
      change dotProduct s (fun q=>T.W i q p)=0
      simpa [leftApply_eq_vecMul,Matrix.vecMul,dotProduct] using hz
    let L:(Fin 3→K)→ₗ[K]Matrix (Fin 3) (Fin 3) K:={
      toFun v:=(v p/leftApply s (T.W i) p) • T.W i
      map_add' v w:=by simp only [Pi.add_apply,add_div,add_smul]
      map_smul' c v:=by simp only [Pi.smul_apply,smul_eq_mul,mul_div_assoc,smul_smul,RingHom.id_apply] }
    have hL:L (leftApply s (T.W i))=T.W i:=by
      change (leftApply s (T.W i) p/leftApply s (T.W i) p) • T.W i=_
      rw [div_self hsp,one_smul]
    have hplane:∀ B∈E,leftApply s B=0:=by
      rintro _ ⟨q,hq,rfl⟩
      rw [leftApply_eq_vecMul]
      change Matrix.vecMul s (Matrix.vecMulVec y q)=0
      rw [Matrix.vecMul_vecMulVec,hsy,zero_smul]
    obtain ⟨T',hT',hE',_⟩:=graphWDeletion_native_test h s L G {i} E hE hplane (fun j hj=>by
      have he:j=i:=Finset.mem_singleton.mp hj
      subst j;exact hL)
    have hh:=native_two_support hT'.rotate.rotate _ E hE' (by omega)
    rw [Fintype.card_fin,Finset.card_map,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hi),Finset.card_singleton] at hh
    omega
  have hp:=strong_point3 h.rotate.rotate hI y hy G (fun i hi q=>by
    obtain ⟨r,hr⟩:=hW i hi
    exact ⟨r q,fun p=>by
      have he: T.W i p q=y p*r q:=(congrFun (congrFun hr p) q).symm
      change T.W i p q=r q*y p
      simpa [mul_comm] using he⟩)
  omega

#print axioms normal_offpoint_native_impossible
end M3Foundation
