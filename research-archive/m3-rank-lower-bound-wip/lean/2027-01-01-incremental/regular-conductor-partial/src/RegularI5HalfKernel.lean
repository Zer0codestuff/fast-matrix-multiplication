import RegularI5HalfGroups
/-! Right projection is injective on the literal H half-bank, hence
projecting the literal cross-k kernel is exactly the projected
cross-k kernel. Its dimension is three or four, and the projected
kernel is exactly three. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
section Abstract
variable {K X Y A B:Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B]

theorem mapped_kernel_of_injective_quotient_square (D:Submodule K X)
    (P:X→ₗ[K]Y) (H:X→ₗ[K]A) (Hr:Y→ₗ[K]B) (Pr:A→ₗ[K]B)
    (hcomm:Hr.comp P=Pr.comp H) (hi:Function.Injective (Pr.domRestrict (D.map H))):
    (D⊓H.ker).map P=(D.map P)⊓Hr.ker:=by
  apply le_antisymm
  · rintro y ⟨x,⟨hx,hH⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    change (Hr.comp P) x=0
    rw [hcomm,LinearMap.comp_apply,LinearMap.mem_ker.mp hH,map_zero]
  · rintro y ⟨⟨x,hx,rfl⟩,hHr⟩
    refine ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    have he:Pr (H x)=0:=by
      change (Pr.comp H) x=0
      rw [←hcomm]
      exact LinearMap.mem_ker.mp hHr
    have hh:(⟨H x,⟨x,hx,rfl⟩⟩:D.map H)=0:=hi (by simpa using he)
    exact congrArg Subtype.val hh
end Abstract
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem semiHalf_project_right_commute (f g:Fin 3→K):
    (semiHalfProject (K:=K) (R:=Fin 2)).comp (literalRightProbeMap f g)=
      (semiHalfRightMap f g).comp (semiHalfProject (K:=K) (R:=Fin 3)):=by
  apply LinearMap.ext
  intro M
  ext p q
  rfl

theorem semi_literal_half_bank (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I):
    (literalDMap T G semiAxes (unitVec 2)).range.map (semiHalfProject (K:=K) (R:=Fin 3))=
      dyadTwoBank (fun i:G=>semiHalfLeft (T.W i.val)) (fun i:G=>(T.V i.val).mulVec (unitVec 2)):=by
  classical
  let D:=literalDMap T G semiAxes (unitVec 2)
  let H:=semiHalfProject (K:=K) (R:=Fin 3)
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    change H (∑ i:G,x i•Matrix.vecMulVec (dropResponseRows semiAxes (T.W i.val)) ((T.V i.val).mulVec (unitVec 2)))∈_
    rw [map_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [map_smul,semiHalfProject_dyad]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨D (Pi.single i 1),⟨Pi.single i 1,rfl⟩,?_⟩
    have he:D (Pi.single i 1)=Matrix.vecMulVec (dropResponseRows semiAxes (T.W i.val)) ((T.V i.val).mulVec (unitVec 2)):=by
      simp [D,literalDMap,bankMap,Pi.single_apply,ite_smul]
    rw [he,semiHalfProject_dyad]
    rfl

theorem RegularResponseRows.semi_half_kernel_dimensions
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (G:Finset I) (FR:SemiHalfGroupFrame c G)
    (hD:Module.finrank K (literalDMap T G semiAxes (unitVec 2)).range≤7)
    (hL:Module.finrank K ((literalDMap T G semiAxes (unitVec 2)).range.map (literalRightProbeMap c.f c.g))=6):
    let D:=(literalDMap T G semiAxes (unitVec 2)).range
    let D0:=D⊓(semiHalfProject (K:=K) (R:=Fin 3)).ker
    (Module.finrank K D0=3∨Module.finrank K D0=4)∧
    Module.finrank K (D0.map (literalRightProbeMap c.f c.g))=3:=by
  let D:=(literalDMap T G semiAxes (unitVec 2)).range
  let P:=literalRightProbeMap c.f c.g
  let H:=semiHalfProject (K:=K) (R:=Fin 3)
  let Hr:=semiHalfProject (K:=K) (R:=Fin 2)
  let Pr:=semiHalfRightMap c.f c.g
  have hEq:D.map H=dyadTwoBank (fun i:G=>semiHalfLeft (T.W i.val)) (fun i:G=>(T.V i.val).mulVec (unitVec 2)):=semi_literal_half_bank T G
  have hh:Module.finrank K (D.map H)=3:=by rw [hEq];exact FR.hRank
  have hD0:=finrank_map_inf_ker D H
  have hUL:=Submodule.finrank_map_le P D
  have hi:Function.Injective (Pr.domRestrict (D.map H)):=hEq.symm ▸ FR.hInj
  have hComm:Hr.comp P=Pr.comp H:=semiHalf_project_right_commute c.f c.g
  have hK:=mapped_kernel_of_injective_quotient_square D P H Hr Pr hComm hi
  have hPr:Module.finrank K ((D.map H).map Pr)=3:=by
    have he:=LinearMap.finrank_range_of_inj hi
    rw [LinearMap.range_domRestrict,hh] at he
    exact he
  have hhmap:(D.map P).map Hr=(D.map H).map Pr:=by
    rw [←Submodule.map_comp,←Submodule.map_comp,hComm]
  have hdProj:=finrank_map_inf_ker (D.map P) Hr
  rw [hhmap,hPr,←hK] at hdProj
  change Module.finrank K D≤7 at hD
  change Module.finrank K (D.map P)=6 at hL
  change (Module.finrank K ↥(D⊓H.ker)=3∨Module.finrank K ↥(D⊓H.ker)=4)∧Module.finrank K ((D⊓H.ker).map P)=3
  exact ⟨by omega,by omega⟩

#print axioms mapped_kernel_of_injective_quotient_square
#print axioms semi_literal_half_bank
#print axioms RegularResponseRows.semi_half_kernel_dimensions
end M3Atoms
