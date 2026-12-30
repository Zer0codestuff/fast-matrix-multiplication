import NativeFiveStrict
import LiteralTwoCapacity
import NativeProjectionMinimum
import SharpPlane
/-! Native six-dimensional support ≥15 via one exact selector cut;
rectangular normal banks excluded by graph deletion in the original
full tape, with exact correction terms and sharp physical plane capacity. -/
namespace M3Native
open scoped BigOperators Matrix
open M3Foundation M3Conductor M3Pointcap M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem native_six15
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hE:supported T G E) (h6:Module.finrank K E=6):15≤G.card:=by
  classical
  have hn:E≠⊥:=by intro he; rw [he,finrank_bot] at h6; omega
  obtain ⟨i,E',hi,_,hE',hd⟩:=native_test_delete_one h G E hE hn
  have hh:=native_five14 h (by simp) (G.erase i) E' hE' (by omega)
  rw [Finset.card_erase_of_mem hi] at hh
  omega

theorem native_six_U_annihilator
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (hG:G.card≤15) (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hE:supported T G E) (h6:Module.finrank K E=6)
    (p:Fin 3→K) (hpE:∀ C∈E,leftApply p C=0) : ∀ i∈G,leftApply p (T.U i)=0 := by
  classical
  intro i hi
  by_contra! hni
  obtain ⟨q,hq0⟩:=M3Pointcap.exists_nonzero_coord hni
  let L:(Fin 3→K)→ₗ[K]Matrix (Fin 3) (Fin 3) K:={
    toFun v:=(v q/leftApply p (T.U i) q) • T.U i
    map_add' v w:=by simp only [Pi.add_apply,add_div,add_smul]
    map_smul' c v:=by simp only [Pi.smul_apply,smul_eq_mul,mul_div_assoc,smul_smul,RingHom.id_apply] }
  have hL:L (leftApply p (T.U i))=T.U i:=by
    change (leftApply p (T.U i) q/leftApply p (T.U i) q) • T.U i=_
    rw [div_self hq0,one_smul]
  have hE':supported T.rotate.rotate.rotate G E:=hE
  obtain ⟨T',hT',hE'',_⟩:=graphWDeletion_native_test (T:=T.rotate) h.rotate
    p L G {i} E hE' hpE (fun j hj=>by
      have he:j=i:=Finset.mem_singleton.mp hj
      subst j; exact hL)
  have hh:=native_six15 hT'.rotate.rotate _ E hE'' h6
  rw [Finset.card_map,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hi),Finset.card_singleton] at hh
  omega

theorem deleted_fullrow_normals_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (L:Finset I) (hL:6≤L.card)
    (r:Fin 3→K) (hr:r≠0)
    (hBank:∀ i∈L,T.V i∈rowOnlyBank (P:=Fin 3) (K∙r)) :False := by
  classical
  let N:=rowOnlyBank (P:=Fin 3) (K∙r)
  let E:=normalTests N
  let G:=Finset.univ\L
  have hN:Module.finrank K N=3:=by rw [rowOnlyBank_finrank,finrank_span_singleton hr,Fintype.card_fin,mul_one]
  have hE6:Module.finrank K E=6:=by
    have hh:=normalTests_finrank N
    simp only [hN,Fintype.card_fin] at hh
    change Module.finrank K E+3=9 at hh
    omega
  have hE:supported T.rotate.rotate G E:=by
    intro B hB i hi
    have hiL:i∈L:=by simpa [G] using hi
    exact T.beta_zero_of_normal N B hB i (hBank i hiL)
  have hG15:G.card≤15:=by
    rw [show G=Finset.univ\L from rfl,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ L),Finset.card_univ]
    omega
  have hGl:=native_six15 h.rotate.rotate G E hE hE6
  have hpE:∀ B∈E,leftApply r B=0:=by
    intro B hB
    funext q
    have ht:Matrix.vecMulVec ((Pi.single q (1:K):Fin 3→K)) r∈N:=by
      intro p
      change ((Pi.single q (1:K):Fin 3→K) p) • r∈K∙r
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hz:traceLinearMap B (Matrix.vecMulVec ((Pi.single q (1:K):Fin 3→K)) r)=0:=
      (mem_normalTests N B).mp hB _ ht
    rw [trace_outer_normal,Matrix.dotProduct_mulVec,dotProduct_single,mul_one] at hz
    simpa [leftApply_eq_vecMul] using hz
  have hW:=native_six_U_annihilator h.rotate.rotate G hG15 E hE hE6 r hpE
  let H:Submodule K (Fin 3→K):=(dotLin r).ker
  have hH:Module.finrank K H=2:=normal_perp_dim_two r hr
  have hPlane:planeGroup T.rotate.rotate H G:=by
    intro i hi j
    have hh:=congrFun (hW i hi) j
    apply LinearMap.mem_ker.mpr
    change dotProduct r (fun p=>T.rotate.rotate.U i p j)=0
    simpa [leftApply_eq_vecMul,Matrix.vecMul,dotProduct] using hh
  have h8:=sharp_plane8 h.rotate.rotate (by simp) (by simp) (by simp) hI H hH G hPlane
  omega

theorem deleted_fullcol_normals_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (L:Finset I) (hL:6≤L.card)
    (a:Fin 3→K) (ha:a≠0) (hBank:∀ i∈L,T.V i∈normalColumnBank a) :False:=by
  apply deleted_fullrow_normals_impossible h.reverse hI L hL a ha
  intro i hi p
  obtain ⟨r,hr⟩:=hBank i hi
  change (fun q=>T.V i q p)∈K∙a
  rw [← hr]
  change (fun q=>a q*r p)∈K∙a
  exact Submodule.mem_span_singleton.mpr ⟨r p,by funext q; exact mul_comm _ _⟩

#print axioms native_six15
#print axioms native_six_U_annihilator
#print axioms deleted_fullrow_normals_impossible
#print axioms deleted_fullcol_normals_impossible
end M3Native
