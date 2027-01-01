import NativeProjectionMinimum
import FullPointSixDual
import FullPointFiveCapacity

/-! Native three-space tests in a physical plane on at most ten labels
leave at most one graph-deletion pivot. Keep the actual correction
formula for the surviving original W matrices. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Native M3PlaneFilter M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem native_plane_three_projection_single
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact) (hi:Fintype.card I≤21)
    (r:Fin 3→K) (hr:r≠0) (E:Submodule K (FullPointMat K)) (he:Module.finrank K E=3)
    (hplane:∀ B∈E,leftApply r B=0) (G:Finset I) (hG:G.card≤10)
    (hE:supported T.rotate.rotate G E) :
    ∃ d∈G,∃ p:Fin 3,leftApply r (T.W d) p≠0 ∧ G.card=10 := by
  let H:Submodule K (Fin 3→K):=(dotLin r).ker
  have hHd:Module.finrank K H=2:=by
    have hh:=nonzeroForm_ker_finrank (dotLin r) (fun hz=>hr (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K H+1=3 at hh
    omega
  have hG9:9≤G.card:=by
    simpa using native_three h.rotate.rotate (by decide) (by decide) G E hE he
  have hex:∃ d∈G,leftApply r (T.W d)≠0 := by
    by_contra! hz
    have hW:∀ i∈G,T.rotate.rotate.U i∈columnBank H:=by
      intro i hi p
      apply LinearMap.mem_ker.mpr
      simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin,MatrixTape.rotate] using congrFun (hz i hi) p
    have hh:=exact_plane_capacity8 h.rotate.rotate hi H hHd G hW
    omega
  obtain ⟨d,hd,hd0⟩:=hex
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hd0
  let L:(Fin 3→K)→ₗ[K]FullPointMat K:={
    toFun:=fun v=>(v p / leftApply r (T.W d) p) • T.W d
    map_add':=by intro x y;simp [add_div,add_smul]
    map_smul':=by intro c x;simp [mul_div_assoc,smul_smul] }
  have hL:L (leftApply r (T.W d))=T.W d:=by
    change (leftApply r (T.W d) p / leftApply r (T.W d) p) • T.W d=_
    rw [div_self hp,one_smul]
  obtain ⟨T',hT',hE',_⟩:=graphWDeletion_native_test h r L G {d} E hE hplane
    (fun j hj=>by have heq:=Finset.mem_singleton.mp hj;subst j;exact hL)
  have hh:=native_three hT'.rotate.rotate (by decide) (by decide) _ E hE' he
  rw [Fintype.card_fin,Finset.card_map,Finset.card_sdiff,Finset.inter_eq_left.mpr
    (Finset.singleton_subset_iff.mpr hd),Finset.card_singleton] at hh
  exact ⟨d,hd,p,hp,by omega⟩

theorem projected_nine_tape
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (r:Fin 3→K) (E:Submodule K (FullPointMat K))
    (hplane:∀ B∈E,leftApply r B=0) (G:Finset I)
    (hE:supported T.rotate.rotate G E)
    (d:I) (p:Fin 3) (hp:leftApply r (T.W d) p≠0) :
    ∃ (T':MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Sum I (Fin 3×Fin 3))),
      T'.BrentExact∧
      supported T'.rotate.rotate ((G\{d}).map Function.Embedding.inl) E∧
      (∀ i,T'.U (Sum.inl i)=T.U i)∧
      (∀ i,T'.W (Sum.inl i)=T.W i-(leftApply r (T.W i) p/leftApply r (T.W d) p) • T.W d)∧
      (∀ i,i≠d→∀ B,T'.beta B (Sum.inl i)=T.beta B i) := by
  let L:(Fin 3→K)→ₗ[K]FullPointMat K:={
    toFun:=fun v=>(v p / leftApply r (T.W d) p) • T.W d
    map_add':=by intro x y;simp [add_div,add_smul]
    map_smul':=by intro c x;simp [mul_div_assoc,smul_smul] }
  have hL:L (leftApply r (T.W d))=T.W d:=by
    change (leftApply r (T.W d) p / leftApply r (T.W d) p) • T.W d=_
    rw [div_self hp,one_smul]
  let T₁:=graphWExtension T r L
  let D':Finset (Sum I (Fin 3×Fin 3)):={Sum.inl d}
  have hz:∀ j∈D',T₁.W j=0:=by
    intro j hj
    have heq:j=Sum.inl d:=Finset.mem_singleton.mp hj
    subst j
    change T.W d-L (leftApply r (T.W d))=0
    rw [hL,sub_self]
  let T₂:=zeroVOn T₁ D'
  have hex:=zeroVOn_exact (graphWExtension_exact h r L) D' hz
  have hbeta:∀ i,i≠d→∀ B,T₂.beta B (Sum.inl i)=T.beta B i:=by
    intro i hi B
    simp [T₂,T₁,zeroVOn,D',MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate,graphWExtension,hi]
  refine ⟨T₂,hex,?_,fun i=>rfl,fun i=>rfl,hbeta⟩
  intro B hB j hj
  change T₂.beta B j=0
  by_cases hjD:j∈D'
  · simp [T₂,zeroVOn,MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate,hjD]
  · have hb:T₂.beta B j=T₁.beta B j:=by
      simp [T₂,zeroVOn,MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate,hjD]
    rw [hb]
    cases j with
    | inl i=>
      rw [show T₁.beta B (Sum.inl i)=T.beta B i from graphWExtension_beta_inl T r L B i]
      have hid:i≠d:=fun he=>hjD (by simp [D',he])
      have hiG:i∉G:=fun h=>hj (Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨h,by simpa using hid⟩,rfl⟩)
      exact hE B hB i hiG
    | inr pq=>exact graphWExtension_beta_inr T r L B pq (hplane B hB)

set_option pp.fullNames true
#print axioms native_plane_three_projection_single
#print axioms projected_nine_tape
end M3Integration
