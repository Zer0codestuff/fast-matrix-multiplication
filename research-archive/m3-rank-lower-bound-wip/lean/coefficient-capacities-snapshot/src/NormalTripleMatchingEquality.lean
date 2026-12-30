import NormalTripleMatchingKernel
/-! Equality shape of the two-plane response matching kernel. No native
rank inequality is imported for the quotient tape. -/
namespace M3Foundation
open scoped BigOperators
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]

def rowMiddle : RowTriple X→ₗ[K]X :=
  (LinearMap.fst K X X).comp (LinearMap.snd K X (X×X))

def rowLast : RowTriple X→ₗ[K]X :=
  (LinearMap.snd K X X).comp (LinearMap.snd K X (X×X))

def rowOnlyThird : X→ₗ[K]RowTriple X where
  toFun x:=(0,0,x)
  map_add' x y:=Prod.ext (by simp) (Prod.ext (by simp) rfl)
  map_smul' c x:=Prod.ext (by simp) (Prod.ext (by simp) rfl)

set_option backward.isDefEq.respectTransparency false in
theorem row_match_kernel_shape (E:Submodule K (RowTriple X))
    (hX:Module.finrank K X=3) (he:Module.finrank K E=7)
    (hk:8≤Module.finrank K (rowMatchKernel E)) :
    ∃ F:Submodule K X,Module.finrank K F≤2 ∧
      ∀ x∈E,x.2.1∈F∧x.2.2∈F := by
  let A:=E⊓rowPlaneOne (K:=K) (X:=X)
  let B:=E⊓rowPlaneTwo (K:=K) (X:=X)
  let C:=E⊓rowLine (K:=K) (X:=X)
  have hc:Module.finrank K C≤3:=by
    have hh:=Submodule.finrank_mono (show C≤rowLine from inf_le_right)
    rw [rowLine_dim,hX] at hh
    exact hh
  have hAB:A⊓B=C:=by
    change (E⊓rowPlaneOne)⊓(E⊓rowPlaneTwo)=E⊓rowLine
    rw [← rowPlane_inf]
    simp [inf_assoc,inf_left_comm]
  have hSum:=Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hAB] at hSum
  have hle:A⊔B≤E:=sup_le inf_le_left inf_le_left
  have hSup:=Submodule.finrank_mono hle
  have hBounds:=row_match_kernel_bounds E
  change Module.finrank K (rowMatchKernel E)≤Module.finrank K A+Module.finrank K C ∧
    Module.finrank K (rowMatchKernel E)≤Module.finrank K B+Module.finrank K C at hBounds
  have hC:Module.finrank K C=3:=by omega
  have hA:Module.finrank K A=5:=by omega
  have hB:Module.finrank K B=5:=by omega
  have hEq:A⊔B=E:=Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hLine:(rowLine (K:=K) (X:=X))≤E:=by
    have hcEq:C=rowLine:=Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [rowLine_dim,hX,hC])
    rw [← hcEq]
    exact inf_le_left
  let F:=A.map (rowMiddle (K:=K) (X:=X))
  let F':=B.map (rowLast (K:=K) (X:=X))
  have hAline:(rowLine (K:=K) (X:=X))≤A:=by
    apply le_inf hLine
    intro x hx
    exact (rowPlaneOne_mem x).mpr ((rowLine_mem x).mp hx).2
  have hBline:(rowLine (K:=K) (X:=X))≤B:=by
    apply le_inf hLine
    intro x hx
    exact (rowPlaneTwo_mem x).mpr ((rowLine_mem x).mp hx).1
  let F1:=F.map (rowOnlySecond (K:=K) (X:=X))
  let F2:=F'.map (rowOnlyThird (K:=K) (X:=X))
  have hF1:F1≤A:=by
    rintro _ ⟨x,⟨y,hy,rfl⟩,rfl⟩
    have hz:y.2.2=0:=(rowPlaneOne_mem y).mp hy.2
    have hl:rowCentral y.1∈A:=hAline ⟨y.1,rfl⟩
    have hh:=A.sub_mem hy hl
    have heq:y-rowCentral (K:=K) y.1=rowOnlySecond (K:=K) (rowMiddle (K:=K) y):=by
      rcases y with ⟨u,v,w⟩
      change w=0 at hz
      change (u-u,v-0,w-0)=(0,v,0)
      simp [hz]
    rwa [heq] at hh
  have hF2:F2≤B:=by
    rintro _ ⟨x,⟨y,hy,rfl⟩,rfl⟩
    have hz:y.2.1=0:=(rowPlaneTwo_mem y).mp hy.2
    have hl:rowCentral y.1∈B:=hBline ⟨y.1,rfl⟩
    have hh:=B.sub_mem hy hl
    have heq:y-rowCentral (K:=K) y.1=rowOnlyThird (K:=K) (rowLast (K:=K) y):=by
      rcases y with ⟨u,v,w⟩
      change v=0 at hz
      change (u-u,v-0,w-0)=(0,0,w)
      simp [hz]
    rwa [heq] at hh
  have hDisj1:Disjoint (rowLine (K:=K) (X:=X)) F1:=by
    apply Submodule.disjoint_def.mpr
    intro y hy1 hy2
    obtain ⟨x,hx,rfl⟩:=hy2
    have hh:=(rowLine_mem (rowOnlySecond x)).mp hy1
    have hz:x=0:=hh.1
    rw [hz,map_zero]
  have hDisj2:Disjoint (rowLine (K:=K) (X:=X)) F2:=by
    apply Submodule.disjoint_def.mpr
    intro y hy1 hy2
    obtain ⟨x,hx,rfl⟩:=hy2
    have hh:=(rowLine_mem (rowOnlyThird x)).mp hy1
    have hz:x=0:=hh.2
    rw [hz,map_zero]
  have hi1:Function.Injective (rowOnlySecond (K:=K) (X:=X)):=fun x y h=>congrArg (fun z:RowTriple X=>z.2.1) h
  have hi2:Function.Injective (rowOnlyThird (K:=K) (X:=X)):=fun x y h=>congrArg (fun z:RowTriple X=>z.2.2) h
  have he1:Module.finrank K F1=Module.finrank K F:=(Submodule.equivMapOfInjective _ hi1 F).finrank_eq.symm
  have he2:Module.finrank K F2=Module.finrank K F':=(Submodule.equivMapOfInjective _ hi2 F').finrank_eq.symm
  have hd1:=Submodule.finrank_sup_add_finrank_inf_eq (rowLine (K:=K) (X:=X)) F1
  have hd2:=Submodule.finrank_sup_add_finrank_inf_eq (rowLine (K:=K) (X:=X)) F2
  rw [hDisj1.eq_bot,finrank_bot,rowLine_dim,hX,he1] at hd1
  rw [hDisj2.eq_bot,finrank_bot,rowLine_dim,hX,he2] at hd2
  have hs1:=Submodule.finrank_mono (sup_le hAline hF1)
  have hs2:=Submodule.finrank_mono (sup_le hBline hF2)
  have hF:Module.finrank K F≤2:=by omega
  have hF':Module.finrank K F'≤2:=by omega
  let G:=rowMatchKernel E
  have hmem(x:G):x.val.2.2∈F⊓F':=by
    constructor
    · exact ⟨rowFirst x.val,⟨x.property.1,⟨x.val,rfl⟩⟩,rfl⟩
    · exact ⟨rowSecond x.val,⟨x.property.2,⟨x.val,rfl⟩⟩,rfl⟩
  let J:G→ₗ[K](X×X×↥(F⊓F')):={
    toFun x:=(x.val.1,x.val.2.1,⟨x.val.2.2,hmem x⟩)
    map_add' x y:=rfl
    map_smul' c x:=rfl }
  have hi:Function.Injective J:=by
    intro x y heq
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z:X×X×↥(F⊓F')=>z.1) heq)
      (Prod.ext (congrArg (fun z:X×X×↥(F⊓F')=>z.2.1) heq)
        (congrArg (fun z:X×X×↥(F⊓F')=>z.2.2.val) heq))
  have hfRank:=LinearMap.finrank_le_finrank_of_injective hi
  change Module.finrank K (rowMatchKernel E)≤_ at hfRank
  simp only [Module.finrank_prod,hX] at hfRank
  have hCommon:2≤Module.finrank K ↥(F⊓F'):=by omega
  have hEqF:F=F':=by
    have h1:F⊓F'=F:=Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    have h2:F⊓F'=F':=Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
    exact h1.symm.trans h2
  refine ⟨F,hF,?_⟩
  intro x hx
  rw [← hEq] at hx
  obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hx
  have h1:a.2.2=0:=(rowPlaneOne_mem a).mp ha.2
  have h2:b.2.1=0:=(rowPlaneTwo_mem b).mp hb.2
  constructor
  · change a.2.1+b.2.1∈F
    rw [h2,add_zero]
    exact ⟨a,ha,rfl⟩
  · change a.2.2+b.2.2∈F
    rw [h1,zero_add,hEqF]
    exact ⟨b,hb,rfl⟩

#print axioms row_match_kernel_shape
end M3Foundation
