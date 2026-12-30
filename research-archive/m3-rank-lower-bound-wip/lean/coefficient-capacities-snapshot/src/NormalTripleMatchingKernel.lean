import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! Abstract matching of two physical row-plane components, with a
common central row. This is the finite-dimensional kernel estimate in
the alternating and mixed-compression native response arguments. -/
namespace M3Foundation
open scoped BigOperators
variable {K X:Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]

abbrev RowTriple (X:Type*) := X×X×X

def rowFirst : RowTriple X→ₗ[K]RowTriple X where
  toFun x:=(x.1,x.2.2,0)
  map_add' x y:=Prod.ext rfl (Prod.ext (by simp) (by simp))
  map_smul' c x:=Prod.ext rfl (Prod.ext rfl (smul_zero c).symm)

def rowSecond : RowTriple X→ₗ[K]RowTriple X where
  toFun x:=(x.2.1,0,x.2.2)
  map_add' x y:=Prod.ext rfl (Prod.ext (by simp) (by simp))
  map_smul' c x:=Prod.ext rfl (Prod.ext (smul_zero c).symm rfl)

def rowCentral : X→ₗ[K]RowTriple X where
  toFun x:=(x,0,0)
  map_add' x y:=Prod.ext rfl (Prod.ext (by simp) (by simp))
  map_smul' c x:=Prod.ext rfl (Prod.ext (smul_zero c).symm (smul_zero c).symm)

def rowPlaneOne : Submodule K (RowTriple X) :=
  (rowFirst (K:=K) (X:=X)).range

def rowPlaneTwo : Submodule K (RowTriple X) :=
  (rowSecond (K:=K) (X:=X)).range

def rowLine : Submodule K (RowTriple X) :=
  (rowCentral (K:=K) (X:=X)).range

def rowMatchKernel (E:Submodule K (RowTriple X)) : Submodule K (RowTriple X) :=
  E.comap rowFirst⊓E.comap rowSecond

theorem rowPlaneOne_mem (v:RowTriple X) : v∈rowPlaneOne (K:=K) ↔ v.2.2=0 := by
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  · intro h
    exact ⟨(v.1,0,v.2.1),Prod.ext rfl (Prod.ext rfl h.symm)⟩

theorem rowPlaneTwo_mem (v:RowTriple X) : v∈rowPlaneTwo (K:=K) ↔ v.2.1=0 := by
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  · intro h
    exact ⟨(0,v.1,v.2.2),Prod.ext rfl (Prod.ext h.symm rfl)⟩

theorem rowLine_mem (v:RowTriple X) : v∈rowLine (K:=K) ↔ v.2.1=0∧v.2.2=0 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨rfl,rfl⟩
  · intro h
    exact ⟨v.1,Prod.ext rfl (Prod.ext h.1.symm h.2.symm)⟩

theorem rowPlane_inf : (rowPlaneOne (K:=K) (X:=X))⊓rowPlaneTwo=rowLine := by
  ext v
  change (v∈rowPlaneOne∧v∈rowPlaneTwo)↔v∈rowLine
  rw [rowPlaneOne_mem,rowPlaneTwo_mem,rowLine_mem,and_comm]

theorem rowLine_dim : Module.finrank K (rowLine (K:=K) (X:=X))=Module.finrank K X := by
  have hi:Function.Injective (rowCentral (K:=K) (X:=X)):=fun x y he=>congrArg Prod.fst he
  exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm

def rowOnlySecond : X→ₗ[K]RowTriple X where
  toFun x:=(0,x,0)
  map_add' x y:=Prod.ext (by simp) (Prod.ext rfl (by simp))
  map_smul' c x:=by simp

def rowLiftOne : RowTriple X→ₗ[K]RowTriple X where
  toFun x:=(x.1,0,x.2.1)
  map_add' x y:=Prod.ext rfl (Prod.ext (by simp) rfl)
  map_smul' c x:=Prod.ext rfl (Prod.ext (by simp) rfl)

def rowLiftTwo : RowTriple X→ₗ[K]RowTriple X where
  toFun x:=(0,x.1,x.2.2)
  map_add' x y:=Prod.ext (by simp) (Prod.ext rfl rfl)
  map_smul' c x:=Prod.ext (by simp) (Prod.ext rfl rfl)

theorem row_match_kernel_bounds (E:Submodule K (RowTriple X)) :
    Module.finrank K (rowMatchKernel E)≤Module.finrank K ↥(E⊓rowPlaneOne)+Module.finrank K ↥(E⊓rowLine) ∧
    Module.finrank K (rowMatchKernel E)≤Module.finrank K ↥(E⊓rowPlaneTwo)+Module.finrank K ↥(E⊓rowLine) := by
  let G:=rowMatchKernel E
  let A:=E⊓rowPlaneOne (K:=K) (X:=X)
  let B:=E⊓rowPlaneTwo (K:=K) (X:=X)
  let C:=E⊓rowLine (K:=K) (X:=X)
  let W1:Submodule K (RowTriple X):=(rowOnlySecond (K:=K) (X:=X)).range
  let W2:Submodule K (RowTriple X):=rowLine
  let A':=A.map rowLiftOne
  let B':=B.map rowLiftTwo
  have hGA:G≤A'⊔W1:=by
    intro x hx
    have hxa:rowFirst x∈A:=⟨hx.1,⟨x,rfl⟩⟩
    have hfirst:rowLiftOne (rowFirst x)∈A':=⟨_,hxa,rfl⟩
    have hsecond:rowOnlySecond x.2.1∈W1:=⟨_,rfl⟩
    apply Submodule.mem_sup.mpr
    exact ⟨_,hfirst,_,hsecond,by rcases x with ⟨u,v,w⟩;simp [rowLiftOne,rowFirst,rowOnlySecond]⟩
  have hGB:G≤B'⊔W2:=by
    intro x hx
    have hxb:rowSecond x∈B:=⟨hx.2,⟨x,rfl⟩⟩
    have hfirst:rowLiftTwo (rowSecond x)∈B':=⟨_,hxb,rfl⟩
    have hsecond:rowCentral x.1∈W2:=⟨_,rfl⟩
    apply Submodule.mem_sup.mpr
    exact ⟨_,hfirst,_,hsecond,by rcases x with ⟨u,v,w⟩;simp [rowLiftTwo,rowSecond,rowCentral]⟩
  have hI1:G⊓W1≤C.map rowLiftTwo:=by
    intro x hx
    obtain ⟨y,hy⟩:=hx.2
    have hxc:rowSecond (K:=K) x∈C:=by
      constructor
      · exact hx.1.2
      · rw [← hy]
        exact (rowLine_mem _).mpr ⟨rfl,rfl⟩
    refine ⟨rowSecond x,hxc,?_⟩
    rw [← hy]
    rfl
  have hI2:G⊓W2≤C.map rowLiftOne:=by
    intro x hx
    obtain ⟨y,hy⟩:=hx.2
    have hxc:rowFirst (K:=K) x∈C:=by
      constructor
      · exact hx.1.1
      · rw [← hy]
        exact (rowLine_mem _).mpr ⟨rfl,rfl⟩
    refine ⟨rowFirst x,hxc,?_⟩
    rw [← hy]
    rfl
  have hSup1:G⊔W1≤A'⊔W1:=sup_le hGA le_sup_right
  have hSup2:G⊔W2≤B'⊔W2:=sup_le hGB le_sup_right
  have h1:=Submodule.finrank_sup_add_finrank_inf_eq G W1
  have h2:=Submodule.finrank_sup_add_finrank_inf_eq G W2
  have h3:=Submodule.finrank_sup_add_finrank_inf_eq A' W1
  have h4:=Submodule.finrank_sup_add_finrank_inf_eq B' W2
  have h5:=Submodule.finrank_mono hSup1
  have h6:=Submodule.finrank_mono hSup2
  have h7:Module.finrank K ↥(G⊓W1)≤Module.finrank K C:=
    (Submodule.finrank_mono hI1).trans (Submodule.finrank_map_le _ _)
  have h8:Module.finrank K ↥(G⊓W2)≤Module.finrank K C:=
    (Submodule.finrank_mono hI2).trans (Submodule.finrank_map_le _ _)
  have hA':Module.finrank K A'≤Module.finrank K A:=Submodule.finrank_map_le _ _
  have hB':Module.finrank K B'≤Module.finrank K B:=Submodule.finrank_map_le _ _
  change Module.finrank K G≤Module.finrank K A+Module.finrank K C∧
    Module.finrank K G≤Module.finrank K B+Module.finrank K C
  omega

theorem row_match_kernel_twice (E:Submodule K (RowTriple X)) :
    2*Module.finrank K (rowMatchKernel E)≤
      Module.finrank K E+3*Module.finrank K ↥(E⊓rowLine) := by
  have hb:=row_match_kernel_bounds E
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq (E⊓rowPlaneOne) (E⊓rowPlaneTwo)
  have he:(E⊓rowPlaneOne)⊓(E⊓rowPlaneTwo)=E⊓rowLine:=by
    rw [← rowPlane_inf]
    simp [inf_assoc,inf_left_comm]
  rw [he] at hd
  have hle:(E⊓rowPlaneOne)⊔(E⊓rowPlaneTwo)≤E:=sup_le inf_le_left inf_le_left
  have hh:=Submodule.finrank_mono hle
  omega

#print axioms row_match_kernel_twice
end M3Foundation
