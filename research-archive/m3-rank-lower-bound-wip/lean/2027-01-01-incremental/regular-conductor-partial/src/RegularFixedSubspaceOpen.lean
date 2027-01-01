import RegularLawRankOpen
import Mathlib.LinearAlgebra.Projection
/-! An arbitrary finite family of literal subspaces can be avoided
by a single polynomial open. For every fixed linear map, evaluating
at eta in a fixed subspace forces the whole map into that subspace.
No restriction to rank-one shadows is necessary. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K V J:Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype J]

theorem fixed_subspace_open_family (P:J→(Fin 3→K)→ₗ[K]V) (D:J→Submodule K V):
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→
      ∀ j,P j eta∈D j→(P j).range≤D j:=by
  classical
  have he(j:J):∃ C:Submodule K V,IsCompl C (D j):=by
    obtain ⟨C,hC⟩:=(D j).exists_isCompl
    exact ⟨C,hC.symm⟩
  choose C hC using he
  let F:J→Fin 1→(Fin 3→K)→ₗ[K]V:=fun j _=>((C j).projection (D j) (hC j)).comp (P j)
  obtain ⟨p,hp,hgen⟩:=finite_nColumn_rank_open F
  refine ⟨p,hp,fun eta he j h=>?_⟩
  rintro _ ⟨x,rfl⟩
  by_contra hn
  have h0:((C j).projection (D j) (hC j)) (P j eta)=0:=
    (Submodule.projection_apply_eq_zero_iff (hC j)).mpr h
  have h1:((C j).projection (D j) (hC j)) (P j x)≠0:=
    fun hz=>hn ((Submodule.projection_apply_eq_zero_iff (hC j)).mp hz)
  have hi:=hgen eta he j x ((nColumnMap_one_inj_iff _ _).mpr h1)
  exact ((nColumnMap_one_inj_iff _ _).mp hi) h0

theorem fixed_subspace_open_transport
    (P P':(Fin 3→K)→ₗ[K]V) (D D':Submodule K V)
    (L:V→ₗ[K]V) (hL:Function.Injective L) (c:K) (hc:c≠0) (eta:Fin 3→K)
    (hP:∀ x,P' x=c•L (P x)) (hD:D'=D.map L)
    (h:P eta∈D→P.range≤D):
    P' eta∈D'→P'.range≤D':=by
  intro he
  rw [hP,hD] at he
  have hh:L (P eta)∈D.map L:=by
    have hh:=(D.map L).smul_mem c⁻¹ he
    rwa [smul_smul,inv_mul_cancel₀ hc,one_smul] at hh
  obtain ⟨v,hv,hv'⟩:=hh
  have hm:P eta∈D:=hL hv' ▸ hv
  have hR:=h hm
  rintro _ ⟨x,rfl⟩
  rw [hP,hD]
  exact (D.map L).smul_mem _ ⟨P x,hR ⟨x,rfl⟩,rfl⟩

#print axioms fixed_subspace_open_family
#print axioms fixed_subspace_open_transport
end M3Atoms
