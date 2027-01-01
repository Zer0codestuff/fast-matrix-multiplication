import RegularI5LiteralInactive
import RegularLiteralD7Assembly
/-! Lift a right-direction group's coordinate relations into physical
A testers. The possible one-dimensional defect of the literal D
kernel costs at most one relation. Native multiplication by every
k⊗s with s annihilating the right direction forces a fixed column.
This works with or without the unique inactive coordinate. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

-- Use the restricted alpha map directly; no physical tester outside
-- the retained coordinates is silently forced to vanish.
def retainedAlphaSupport (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G J:Finset I):Submodule K (Matrix (Fin 3) (Fin 3) K):=
  ((extendJToG (K:=K) G J).range).comap (retainedAlphaLin T G)

theorem extendJToG_mem_range_iff (G J:Finset I) (hJG:J⊆G) (x:G→K):
    x∈(extendJToG (K:=K) G J).range↔∀ i:G,i.val∉J→x i=0:=by
  constructor
  · rintro ⟨y,rfl⟩ i hi
    simp [extendJToG,hi]
  · intro hx
    let y:J→K:=fun j=>x ⟨j.val,hJG j.property⟩
    refine ⟨y,?_⟩
    funext i
    by_cases hi:i.val∈J
    · simp [extendJToG,hi,y]
    · simp [extendJToG,hi,hx i hi]

theorem retainedAlphaSupport_iff
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G J:Finset I) (hJG:J⊆G)
    (A:Matrix (Fin 3) (Fin 3) K):
    A∈retainedAlphaSupport T G J↔∀ i∈G,i∉J→T.alpha A i=0:=by
  change retainedAlphaLin T G A∈(extendJToG (K:=K) G J).range↔_
  rw [extendJToG_mem_range_iff G J hJG]
  constructor
  · intro h i hi hn
    exact h ⟨i,hi⟩ hn
  · intro h i hi
    exact h i.val i.property hi

theorem retainedAlphaSupport_dim_bound
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G J:Finset I) (hJG:J⊆G) (hG:G.card=16)
    (hAi:Function.Injective (retainedAlphaLin T G))
    (axes:Fin 2→Fin 3) (k:Fin 3→K)
    (hAD:(retainedAlphaLin T G).range≤(literalDMap T G axes k).ker) :
    J.card+Module.finrank K (literalDMap T G axes k).range≤
      Module.finrank K (retainedAlphaSupport T G J)+Module.finrank K ((literalDMap T G axes k).comp (extendJToG (K:=K) G J)).range+7:=by
  let A:=retainedAlphaLin T G
  let D:=literalDMap T G
  let E:=extendJToG (K:=K) G J
  let L:=D axes k
  let F:=L.comp E
  let H:=retainedAlphaSupport T G J
  have hA:Module.finrank K A.range=9:=by
    rw [LinearMap.finrank_range_of_inj hAi,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self]
  have hFD:=F.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hFD
  have hL:=L.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hG] at hL
  have hEker:F.ker.map E=E.range⊓L.ker:=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩;exact ⟨⟨y,rfl⟩,hy⟩
    · rintro ⟨⟨y,rfl⟩,hy⟩;exact ⟨y,hy,rfl⟩
  have hEdim:Module.finrank K ↥(E.range⊓L.ker)=Module.finrank K F.ker:=by
    rw [←hEker,←(Submodule.equivMapOfInjective _ (extendJToG_injective G J hJG) _).finrank_eq]
  have hHE:H.map A=A.range⊓E.range:=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩;exact ⟨⟨y,rfl⟩,hy⟩
    · rintro ⟨⟨y,rfl⟩,hy⟩;exact ⟨y,hy,rfl⟩
  have hHdim:Module.finrank K H=Module.finrank K ↥(A.range⊓E.range):=by
    rw [←hHE]
    exact (Submodule.equivMapOfInjective _ hAi _).finrank_eq
  have hsum:=Submodule.finrank_sup_add_finrank_inf_eq A.range (E.range⊓L.ker)
  have hSup:=Submodule.finrank_mono (sup_le hAD (show E.range⊓L.ker≤L.ker from inf_le_right))
  have hinf:A.range⊓(E.range⊓L.ker)=A.range⊓E.range:=by
    apply le_antisymm
    · exact inf_le_inf le_rfl inf_le_left
    · exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hAD))
  change Module.finrank K ↥(A.range⊔(E.range⊓L.ker))≤Module.finrank K L.ker at hSup
  rw [hinf,hA,hEdim,←hHdim] at hsum
  change J.card+Module.finrank K L.range≤Module.finrank K H+Module.finrank K F.range+7
  omega

theorem retainedAlphaSupport_pointBank_of_right_line
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hJG:J⊆G) (k v:Fin 3→K) (hk:k≠0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v):retainedAlphaSupport T G J≤pointBank v:=by
  intro A hA p
  rw [←laneAnnihilator_twice (K∙v)]
  apply (Submodule.mem_dualAnnihilator (dotLin (fun j=>A j p))).mpr
  intro s hs
  have hv:dotProduct s v=0:=(Submodule.mem_dualAnnihilator (dotLin s)).mp hs v (Submodule.mem_span_singleton_self v)
  have hz(i:J):dotProduct s ((T.V i.val).mulVec k)=0:=by
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hDir i.val i.property)
    rw [←ht,dotProduct_smul,hv,smul_zero]
  have hN:=literal_alpha_native_outer h G k s hV A
  have hSum:(∑ i:G,(T.alpha A i.val*dotProduct s ((T.V i.val).mulVec k))•T.W i.val)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hI:i.val∈J
    · rw [hz ⟨i.val,hI⟩,mul_zero,zero_smul]
    · rw [(retainedAlphaSupport_iff T G J hJG A).mp hA i.val i.property hI,zero_mul,zero_smul]
  have hrow:Matrix.vecMul s A=0:=by
    apply outer_left_injective k hk
    rw [Matrix.vecMulVec_zero,←hN,hSum]
  have hh:=congrFun hrow p
  change dotProduct (fun j=>A j p) s=0
  rw [dotProduct_comm]
  exact hh

#print axioms retainedAlphaSupport_dim_bound
#print axioms retainedAlphaSupport_pointBank_of_right_line
end M3Atoms
