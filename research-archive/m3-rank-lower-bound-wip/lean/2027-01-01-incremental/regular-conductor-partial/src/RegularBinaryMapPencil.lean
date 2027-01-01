import RegularSimpleHeldSubtotal
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
/-! A pencil on common two-dimensional held banks has a singular
member over an algebraically closed field. Work on the actual
quotient by the first map's kernel; no Jordan form or characteristic
restriction. -/
namespace M3Atoms
open M3Foundation M3Native M3Conductor Module
variable {K V Y:Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem common_rank_two_map_pencil_singular
    (P Q:V→ₗ[K]Y) (hp:Module.finrank K P.range=2)
    (hr:Q.range≤P.range) (hk:P.ker≤Q.ker):
    ∃ t:K,Module.finrank K (Q-t•P).range≤1:=by
  let E:=P.quotKerEquivRange
  let Q0:V→ₗ[K]P.range:=Q.codRestrict P.range (fun x=>hr ⟨x,rfl⟩)
  have hK:P.ker≤Q0.ker:=by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact LinearMap.mem_ker.mp (hk hx)
  let Qb:=P.ker.liftQ Q0 hK
  let L:Module.End K (V⧸P.ker):=E.symm.toLinearMap.comp Qb
  have hd:Module.finrank K (V⧸P.ker)=2:=E.finrank_eq.trans hp
  letI:Nontrivial (V⧸P.ker):=Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  obtain ⟨t,ht⟩:=Module.End.exists_eigenvalue L
  obtain ⟨x,hx⟩:=ht.exists_hasEigenvector
  let M:=L-t•LinearMap.id
  have hxM:x∈M.ker:=by
    apply LinearMap.mem_ker.mpr
    change L x-t•x=0
    rw [hx.apply_eq_smul,sub_self]
  have hNon:M.ker≠⊥:=by intro he;rw [he,Submodule.mem_bot] at hxM;exact hx.2 hxM
  have hdim:=M.finrank_range_add_finrank_ker
  rw [hd] at hdim
  have hkpos:0<Module.finrank K M.ker:=Nat.pos_of_ne_zero (fun he=>hNon (Submodule.finrank_eq_zero.mp he))
  let F:=P.range.subtype.comp E.toLinearMap
  have hFac:Q-t•P=F.comp (M.comp P.ker.mkQ):=by
    ext v
    change Q v-t•P v=F (L (P.ker.mkQ v)-t•P.ker.mkQ v)
    rw [map_sub,map_smul]
    have hQ:F (L (P.ker.mkQ v))=Q v:=by
      change (E (E.symm (Qb (P.ker.mkQ v)))).val=Q v
      rw [E.apply_symm_apply]
      rfl
    have hP:F (P.ker.mkQ v)=P v:=by
      change (P.quotKerEquivRange (P.ker.mkQ v)).val=P v
      rfl
    rw [hQ,hP]
  refine ⟨t,?_⟩
  have hle:(Q-t•P).range≤M.range.map F:=by
    rw [hFac]
    rintro _ ⟨v,rfl⟩
    exact ⟨M (P.ker.mkQ v),⟨_,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono hle).trans ((Submodule.finrank_map_le F M.range).trans (by omega))

#print axioms common_rank_two_map_pencil_singular
end M3Atoms
