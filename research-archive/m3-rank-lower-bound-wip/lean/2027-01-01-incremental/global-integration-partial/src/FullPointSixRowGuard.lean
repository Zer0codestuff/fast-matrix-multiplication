import FullPointSixDual
import NativeProjectionMinimum

/-! Row aggregate two of the exact projected-nine restriction would
put nine unchanged original U matrices into one physical rowplane.
Only the actual sharp plane8 theorem is used on the original tape. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Native M3PlaneFilter M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem projected_nine_rowAggregate_full
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact) (hi:Fintype.card I≤21)
    (T':MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Sum I (Fin 3×Fin 3))) (h':T'.BrentExact)
    (G:Finset I) (hG:G.card=9) (E:Submodule K (FullPointMat K)) (he:Module.finrank K E=3)
    (hE:supported T'.rotate.rotate (G.map Function.Embedding.inl) E)
    (hU:∀ i,T'.U (Sum.inl i)=T.U i) :
    Module.finrank K (rowAggregate E)=3 := by
  have hm:=Submodule.finrank_le (rowAggregate E)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hm
  by_contra hn
  obtain ⟨H,hRH,hH⟩:=extend_to_two (rowAggregate E) (by omega)
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin];omega)
  let tr:FullPointMat K→ₗ[K]FullPointMat K:=(Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  let E':=E.map tr
  let T'':=T'.rotate.rotate.reverse.rotate
  have hE'd:Module.finrank K E'=3:=
    ((Submodule.equivMapOfInjective tr (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective E).finrank_eq.symm).trans he
  have hE'':supported T'' (G.map Function.Embedding.inl) E':=by
    rintro B ⟨C,hC,rfl⟩ j hj
    change T'.rotate.rotate.reverse.rotate.gamma C.transpose j=0
    rw [transpose_gamma]
    exact hE C hC j hj
  have hcol:colAggregate E'≤H:=hRH
  have hplane:∀ j∈G.map (Function.Embedding.inl : I↪Sum I (Fin 3×Fin 3)),T''.U j∈columnBank H:=by
    intro j hj p
    by_contra hnot
    obtain ⟨f,hfn,hf⟩:=Submodule.exists_le_ker_of_notMem hnot
    obtain ⟨a,ha⟩:=dotLin_surjective f
    have htest:∀ C∈E',leftApply a C=0:=by
      intro C hC
      funext s
      have hh:(fun k=>C k s)∈H:=hcol (Submodule.subset_span ⟨C,hC,s,rfl⟩)
      have hz:=LinearMap.mem_ker.mp (hf hh)
      rw [←ha] at hz
      simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin] using hz
    have hz:=native_nine_U_annihilator h'.rotate.rotate.reverse.rotate
      (by decide) (by decide) (by decide) _ (by simpa using hG) E' hE'' hE'd a htest j hj
    have hh:=congrFun hz p
    apply hfn
    rw [←ha]
    simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin] using hh
  have hold:∀ i∈G,T.reverse.rotate.rotate.U i∈columnBank H:=by
    intro i hiG
    have hj:Sum.inl i∈G.map (Function.Embedding.inl : I↪Sum I (Fin 3×Fin 3)):=
      Finset.mem_map.mpr ⟨i,hiG,rfl⟩
    have hh:=hplane (Sum.inl i) hj
    change (T'.U (Sum.inl i)).transpose∈columnBank H at hh
    rw [hU] at hh
    exact hh
  have hc:=exact_plane_capacity8 h.reverse.rotate.rotate hi H hH G hold
  omega

theorem projected_nine_W_nonzero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (G:Finset I) (hG:G.card=9) (E:Submodule K (FullPointMat K)) (he:Module.finrank K E=3)
    (hE:supported T.rotate.rotate G E) : ∀ i∈G,T.W i≠0 := by
  intro i hi hz
  let T':=zeroVOn T {i}
  have hh:T'.BrentExact:=zeroVOn_exact h {i} (fun j hj=>by simpa [Finset.mem_singleton.mp hj] using hz)
  have he':supported T'.rotate.rotate (G\{i}) E:=by
    intro B hB j hj
    change T'.beta B j=0
    by_cases hj':j=i
    · simp [T',zeroVOn,hj',MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate]
    · have hnot:j∉G:=fun h=>hj (Finset.mem_sdiff.mpr ⟨h,by simpa using hj'⟩)
      have hzero:T.beta B j=0:=hE B hB j hnot
      simpa [T',zeroVOn,hj',MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate] using hzero
  have h9:=native_three hh.rotate.rotate (by decide) (by decide) _ E he' he
  rw [Fintype.card_fin,Finset.card_sdiff,Finset.inter_eq_left.mpr
    (Finset.singleton_subset_iff.mpr hi),Finset.card_singleton,hG] at h9
  omega

set_option pp.fullNames true
#print axioms projected_nine_rowAggregate_full
#print axioms projected_nine_W_nonzero
end M3Integration
