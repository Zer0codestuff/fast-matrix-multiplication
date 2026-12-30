import NativeBank
import SymmetricPlane
/-! Symmetric matrices with columns in an arbitrary physical plane.
The direct proof works in characteristic two and on any 3-element index. -/
open scoped BigOperators Matrix
namespace M3Pointcap
open M3Native M3Foundation
variable {K P : Type*} [Field K] [Fintype P]

def symmetricColumns (H : Submodule K (P→K)) : Submodule K (Matrix P P K) where
  carrier := {C | C.transpose=C ∧ C∈columnBank (Q := P) H}
  zero_mem' := ⟨by simp,Submodule.zero_mem _⟩
  add_mem' := by
    intro A B hA hB
    exact ⟨by simp [hA.1,hB.1],Submodule.add_mem _ hA.2 hB.2⟩
  smul_mem' := by
    intro c A hA
    exact ⟨by simp [hA.1],Submodule.smul_mem _ c hA.2⟩

theorem plane_compression (H : Submodule K (P→K)) (hH : Module.finrank K H=2) :
    ∃ (B : Matrix P (Fin 2) K) (R : Matrix (Fin 2) P K),
      ∀ x∈H,B.mulVec (R.mulVec x)=x := by
  classical
  let b := Module.finBasisOfFinrankEq K H hH
  obtain ⟨r,hr⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
  let l := H.subtype.comp b.equivFun.symm.toLinearMap
  refine ⟨l.toMatrix',r.toMatrix',fun x hx=>?_⟩
  rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  have hh := LinearMap.congr_fun hr ⟨x,hx⟩
  change r x=b.equivFun ⟨x,hx⟩ at hh
  rw [hh]
  exact congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨x,hx⟩)

theorem symmetricColumns_finrank_le (H : Submodule K (P→K)) (hH : Module.finrank K H=2) :
    Module.finrank K (symmetricColumns H)≤3 := by
  classical
  obtain ⟨B,R,hBR⟩ := plane_compression H hH
  let E := symmetricColumns H
  have hfix (C : E) : B*R*C.val=C.val := by
    ext p q
    have hh := hBR (fun p=>C.val p q) (C.property.2 q)
    have he : (C.val.mulVec (Pi.single q 1))=(fun p=>C.val p q) := by
      funext p; simp [Matrix.mulVec_single_one,Matrix.col,Matrix.transpose_apply]
    rw [← he,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at hh
    rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hh
    exact congrFun hh p
  have hrecon (C : E) : B*(R*C.val*R.transpose)*B.transpose=C.val := by
    have ht := congrArg Matrix.transpose (hfix C)
    simp only [Matrix.transpose_mul,C.property.1] at ht
    calc
      B*(R*C.val*R.transpose)*B.transpose=(B*R*C.val)*R.transpose*B.transpose := by simp [Matrix.mul_assoc]
      _=C.val*R.transpose*B.transpose := by rw [hfix]
      _=C.val := by simpa [Matrix.mul_assoc] using ht
  let f : E→ₗ[K] (Fin 3→K) :=
    { toFun := fun C => ![(R*C.val*R.transpose) 0 0,(R*C.val*R.transpose) 0 1,(R*C.val*R.transpose) 1 1]
      map_add' C D := by funext i; fin_cases i <;> simp [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
      map_smul' a C := by funext i; fin_cases i <;> simp [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply] }
  have hf : Function.Injective f := by
    intro C D hCD
    let U := R*C.val*R.transpose
    let V := R*D.val*R.transpose
    have hUs : U.transpose=U := by simp [U,Matrix.transpose_mul,C.property.1,Matrix.mul_assoc]
    have hVs : V.transpose=V := by simp [V,Matrix.transpose_mul,D.property.1,Matrix.mul_assoc]
    have h00 : U 0 0=V 0 0 := congrFun hCD 0
    have h01 : U 0 1=V 0 1 := congrFun hCD 1
    have h11 : U 1 1=V 1 1 := congrFun hCD 2
    have h10 : U 1 0=V 1 0 := by
      have hU := congrArg (fun M : Matrix (Fin 2) (Fin 2) K=>M 0 1) hUs
      have hV := congrArg (fun M : Matrix (Fin 2) (Fin 2) K=>M 0 1) hVs
      exact hU.trans (h01.trans hV.symm)
    have he : U=V := by ext i j; fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h11 | exact h10
    apply Subtype.ext
    calc
      C.val=B*U*B.transpose := (hrecon C).symm
      _=B*V*B.transpose := by rw [he]
      _=D.val := hrecon D
  have hd := LinearMap.finrank_le_finrank_of_injective hf
  simpa [E,Module.finrank_fin_fun] using hd

theorem symmetricColumns_pair_le (H₁ H₂ : Submodule K (P→K))
    (h₁ : Module.finrank K H₁=2) (h₂ : Module.finrank K H₂=2) (hP : Fintype.card P=3) :
    Module.finrank K (symmetricColumns H₁⊔symmetricColumns H₂ : Submodule K (Matrix P P K))≤5 := by
  classical
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
  have htop := Submodule.finrank_le (H₁⊔H₂ : Submodule K (P→K))
  rw [Module.finrank_fintype_fun_eq_card,hP] at htop
  have hpos : 0<Module.finrank K (H₁⊓H₂ : Submodule K (P→K)) := by omega
  have hne : (H₁⊓H₂ : Submodule K (P→K))≠⊥ := by intro he; rw [he,finrank_bot] at hpos; omega
  obtain ⟨x,hx,hxn⟩ := (Submodule.ne_bot_iff _).mp hne
  let C := Matrix.vecMulVec x x
  have hC0 : C≠0 := by
    intro he
    obtain ⟨p,hp⟩ := exists_nonzero_coord hxn
    exact mul_ne_zero hp hp (congrFun (congrFun he p) p)
  have hsym : C.transpose=C := by ext p q; simp [C,Matrix.vecMulVec_apply,mul_comm]
  have hmem (H : Submodule K (P→K)) (hh : x∈H) : C∈symmetricColumns H := by
    refine ⟨hsym,fun q=>?_⟩
    have he : (fun p=>C p q)=x q • x := by funext p; simp [C,Matrix.vecMulVec_apply,mul_comm]
    rw [he]
    exact H.smul_mem _ hh
  have hI : (symmetricColumns H₁⊓symmetricColumns H₂ : Submodule K (Matrix P P K))≠⊥ := by
    intro he
    have hh : C∈symmetricColumns H₁⊓symmetricColumns H₂ := ⟨hmem _ hx.1,hmem _ hx.2⟩
    rw [he] at hh
    exact hC0 hh
  have hIpos : 0<Module.finrank K (symmetricColumns H₁⊓symmetricColumns H₂ : Submodule K (Matrix P P K)) :=
    Nat.pos_of_ne_zero (fun he=>hI (Submodule.finrank_eq_zero.mp he))
  have hsum' := Submodule.finrank_sup_add_finrank_inf_eq (symmetricColumns H₁) (symmetricColumns H₂)
  have hb₁ := symmetricColumns_finrank_le H₁ h₁
  have hb₂ := symmetricColumns_finrank_le H₂ h₂
  omega

#print axioms plane_compression
#print axioms symmetricColumns_finrank_le
#print axioms symmetricColumns_pair_le
end M3Pointcap
