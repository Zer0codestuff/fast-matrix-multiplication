import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
/-! Elementary rank of the two-output chain (A x1−B x0,
A x2−B x1). A rank-two endpoint suffices for rank four; two distinct
rank-one endpoints with no common kernel also give rank four. -/
namespace M3Foundation
open Module
variable {K V Y:Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup Y] [Module K Y] [Module.Finite K Y]

def chainPair (A B:V→ₗ[K]Y) : (Fin 3→V)→ₗ[K](Y×Y) where
  toFun x:=(A (x 1)-B (x 0),A (x 2)-B (x 1))
  map_add' x y:=by apply Prod.ext <;> simp [map_add] <;> abel
  map_smul' c x:=by apply Prod.ext <;> simp [map_smul,smul_sub]

theorem chainPair_rank_ge_first (A B:V→ₗ[K]Y) :
    Module.finrank K A.range+Module.finrank K (A.range⊔B.range:Submodule K Y)≤
      Module.finrank K (chainPair A B).range := by
  let R:=(chainPair A B).range
  let F:R→ₗ[K]Y:=(LinearMap.fst K Y Y).comp R.subtype
  have hF:F.range=A.range⊔B.range:=by
    apply le_antisymm
    · rintro a ⟨⟨b,⟨x,rfl⟩⟩,rfl⟩
      change A (x 1)-B (x 0)∈A.range⊔B.range
      exact Submodule.sub_mem _ ((show A.range≤A.range⊔B.range from le_sup_left) ⟨_,rfl⟩) ((show B.range≤A.range⊔B.range from le_sup_right) ⟨_,rfl⟩)
    · apply sup_le
      · rintro a ⟨x,rfl⟩
        refine ⟨⟨chainPair A B ![0,x,0],⟨_,rfl⟩⟩,?_⟩
        change A x-B 0=A x
        simp
      · rintro b ⟨x,rfl⟩
        refine ⟨⟨chainPair A B ![-x,0,0],⟨_,rfl⟩⟩,?_⟩
        change A 0-B (-x)=B x
        simp
  let g:A.range→ₗ[K]R:={
    toFun y:=⟨(0,y.val),by obtain ⟨x,hx⟩:=y.property;refine ⟨![0,0,x],?_⟩;change (A 0-B 0,A x-B 0)=(0,y.val);simp [hx]⟩
    map_add' a b:=by apply Subtype.ext;apply Prod.ext <;> simp
    map_smul' c a:=by apply Subtype.ext;apply Prod.ext <;> simp }
  have hgi:Function.Injective g:=by intro x y he;apply Subtype.ext;exact congrArg (fun z:R=>z.val.2) he
  have hgle:g.range≤F.ker:=by rintro x ⟨a,rfl⟩;rfl
  have hdg:=Submodule.finrank_mono hgle
  rw [LinearMap.finrank_range_of_inj hgi] at hdg
  have hdim:=LinearMap.finrank_range_add_finrank_ker F
  rw [hF] at hdim
  change Module.finrank K A.range+Module.finrank K (A.range⊔B.range:Submodule K Y)≤Module.finrank K R
  omega

theorem chainPair_rank_ge_second (A B:V→ₗ[K]Y) :
    Module.finrank K B.range+Module.finrank K (A.range⊔B.range:Submodule K Y)≤
      Module.finrank K (chainPair A B).range := by
  let R:=(chainPair A B).range
  let F:R→ₗ[K]Y:=(LinearMap.snd K Y Y).comp R.subtype
  have hF:F.range=A.range⊔B.range:=by
    apply le_antisymm
    · rintro a ⟨⟨b,⟨x,rfl⟩⟩,rfl⟩
      change A (x 2)-B (x 1)∈A.range⊔B.range
      exact Submodule.sub_mem _ ((show A.range≤A.range⊔B.range from le_sup_left) ⟨_,rfl⟩) ((show B.range≤A.range⊔B.range from le_sup_right) ⟨_,rfl⟩)
    · apply sup_le
      · rintro a ⟨x,rfl⟩
        refine ⟨⟨chainPair A B ![0,0,x],⟨_,rfl⟩⟩,?_⟩
        change A x-B 0=A x
        simp
      · rintro b ⟨x,rfl⟩
        refine ⟨⟨chainPair A B ![0,-x,0],⟨_,rfl⟩⟩,?_⟩
        change A 0-B (-x)=B x
        simp
  let g:B.range→ₗ[K]R:={
    toFun y:=⟨(y.val,0),by obtain ⟨x,hx⟩:=y.property;refine ⟨![-x,0,0],?_⟩;change (A 0-B (-x),A 0-B 0)=(y.val,0);simp [hx]⟩
    map_add' a b:=by apply Subtype.ext;apply Prod.ext <;> simp
    map_smul' c a:=by apply Subtype.ext;apply Prod.ext <;> simp }
  have hgi:Function.Injective g:=by intro x y he;apply Subtype.ext;exact congrArg (fun z:R=>z.val.1) he
  have hgle:g.range≤F.ker:=by rintro x ⟨a,rfl⟩;rfl
  have hdg:=Submodule.finrank_mono hgle
  rw [LinearMap.finrank_range_of_inj hgi] at hdg
  have hdim:=LinearMap.finrank_range_add_finrank_ker F
  rw [hF] at hdim
  change Module.finrank K B.range+Module.finrank K (A.range⊔B.range:Submodule K Y)≤Module.finrank K R
  omega

theorem chainPair_distinct_lines_rank4 (A B:V→ₗ[K]Y)
    (hV:Module.finrank K V=2) (hA:Module.finrank K A.range=1) (hB:Module.finrank K B.range=1)
    (hdis:Disjoint A.range B.range) (hK:Disjoint A.ker B.ker) :
    4≤Module.finrank K (chainPair A B).range := by
  let F:=chainPair A B
  have hker (x:F.ker):A (x.val 1)=0∧B (x.val 0)=0∧A (x.val 2)=0∧B (x.val 1)=0:=by
    have hh: F x.val=0:=x.property
    have ha: A (x.val 1)=B (x.val 0):=sub_eq_zero.mp (congrArg Prod.fst hh)
    have hb: A (x.val 2)=B (x.val 1):=sub_eq_zero.mp (congrArg Prod.snd hh)
    have ha0:A (x.val 1)=0:=Submodule.disjoint_def.mp hdis _ ⟨_,rfl⟩ (ha.symm ▸ (show B (x.val 0)∈B.range from ⟨_,rfl⟩))
    have hb0:A (x.val 2)=0:=Submodule.disjoint_def.mp hdis _ ⟨_,rfl⟩ (hb.symm ▸ (show B (x.val 1)∈B.range from ⟨_,rfl⟩))
    exact ⟨ha0,ha.symm.trans ha0,hb0,hb.symm.trans hb0⟩
  let g:F.ker→ₗ[K](B.ker×A.ker):={
    toFun x:=(⟨x.val 0,(hker x).2.1⟩,⟨x.val 2,(hker x).2.2.1⟩)
    map_add' x y:=rfl
    map_smul' c x:=rfl }
  have hgi:Function.Injective g:=by
    intro x y he
    apply Subtype.ext
    funext j
    have hx:x.val 1=0:=Submodule.disjoint_def.mp hK _ (hker x).1 (hker x).2.2.2
    have hy:y.val 1=0:=Submodule.disjoint_def.mp hK _ (hker y).1 (hker y).2.2.2
    fin_cases j
    · exact congrArg (fun w:B.ker×A.ker=>w.1.val) he
    · exact hx.trans hy.symm
    · exact congrArg (fun w:B.ker×A.ker=>w.2.val) he
  have hgd:=LinearMap.finrank_le_finrank_of_injective hgi
  rw [Module.finrank_prod] at hgd
  have ha:=LinearMap.finrank_range_add_finrank_ker A
  have hb:=LinearMap.finrank_range_add_finrank_ker B
  rw [hA,hV] at ha
  rw [hB,hV] at hb
  have hf:=LinearMap.finrank_range_add_finrank_ker F
  rw [Module.finrank_pi_fintype (R:=K) (ι:=Fin 3) (M:=fun _=>V)] at hf
  simp [hV] at hf
  change 4≤Module.finrank K F.range
  change 4≤Module.finrank K F.range
  omega

#print axioms chainPair_rank_ge_first
#print axioms chainPair_rank_ge_second
#print axioms chainPair_distinct_lines_rank4
end M3Foundation
