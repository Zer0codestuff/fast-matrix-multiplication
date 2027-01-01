import GroupPlaneCoordinates

/-! Coloop-specific four-coordinate section. This is distinct from
the general full-active Gale group cap assigned to E. A physical
coloop imposes three extra linear equations on every other group.
The only possible two-dimensional coordinate sections are the two
special endpoints of the audited coloop branch. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

namespace ColoopSection
variable (L:Submodule K (Fin 4→K)) (θ η:Fin 2→K) (a b:K)

def yzMap (_L:Submodule K (Fin 4→K)): (Fin 4→K)→ₗ[K](Fin 2→K) where
  toFun z:=![z 1,z 3]
  map_add' x y:=by funext j;fin_cases j <;>rfl
  map_smul' c x:=by funext j;fin_cases j <;>rfl

def yz: L→ₗ[K](Fin 2→K):=(yzMap L).comp L.subtype

def delta:K:=η 0-b*η 1
def sigma (z:Fin 4→K):K:=(θ 0+θ 1)*z 3+(1-a)*z 2
def ell:K:=a*θ 0+θ 1

structure Conditions:Prop where
  x_eq:∀z∈L,z 0= -θ 0*z 1
  delta_eq:∀z∈L,delta η b*sigma θ a z=0
  ell_eq:∀z∈L,ell θ a*z 1=η 1*sigma θ a z

variable {L θ η a b}
theorem yz_injective (h:Conditions L θ η a b) (ha:1-a≠0) (hη:η≠0):
    Function.Injective (yz L):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hy:z.val 1=0:=congrFun hz (0:Fin 2)
  have hz':z.val 3=0:=congrFun hz (1:Fin 2)
  have hx:z.val 0=0:=by rw [h.x_eq _ z.property,hy,mul_zero]
  have hs:sigma θ a z.val=0:=by
    by_cases hη1:η 1=0
    · have hη0:η 0≠0:=by
        intro h0;apply hη;funext j;fin_cases j <;>assumption
      have hd:delta η b≠0:=by simpa [delta,hη1] using hη0
      exact (mul_eq_zero.mp (h.delta_eq _ z.property)).resolve_left hd
    · have he:=h.ell_eq _ z.property
      rw [hy,mul_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hη1
  have hk:z.val 2=0:=by
    simp [sigma,hz'] at hs
    exact hs.resolve_left ha
  apply Subtype.ext
  funext j;fin_cases j <;>assumption

theorem dim_le_two (h:Conditions L θ η a b) (ha:1-a≠0) (hη:η≠0):
    Module.finrank K L≤2:=by
  have hd:=LinearMap.finrank_le_finrank_of_injective (yz_injective h ha hη)
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hd

theorem yz_surjective_of_two (h:Conditions L θ η a b) (ha:1-a≠0) (hη:η≠0)
    (h2:2≤Module.finrank K L):Function.Surjective (yz L):=by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj (yz_injective h ha hη),Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  exact le_antisymm (dim_le_two h ha hη) h2

theorem two_line_forces_pq_zero (h:Conditions L θ η a b) (ha:1-a≠0) (hη:η≠0)
    (h2:2≤Module.finrank K L) (hθ0:θ 0≠0) (D:Matrix (Fin 2) (Fin 2) K)
    (hline:∀z∈L,M3Foundation.TwoTriangle.doubleTop 1 b (planeMatrix θ η z)∈K∙D):
    η 0*(θ 0+θ 1)=0∧θ 0*(η 0-b*η 1)=0:=by
  obtain ⟨x,hx⟩:=yz_surjective_of_two h ha hη h2 (![1,0]:Fin 2→K)
  obtain ⟨z,hz⟩:=yz_surjective_of_two h ha hη h2 (![0,1]:Fin 2→K)
  have hx1:x.val 1=1:=congrFun hx (0:Fin 2)
  have hx3:x.val 3=0:=congrFun hx (1:Fin 2)
  have hz1:z.val 1=0:=congrFun hz (0:Fin 2)
  have hz3:z.val 3=1:=congrFun hz (1:Fin 2)
  have hx0:x.val 0= -θ 0:=by rw [h.x_eq _ x.property,hx1,mul_one]
  have hz0:z.val 0=0:=by rw [h.x_eq _ z.property,hz1,mul_zero]
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hline _ x.property)
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp (hline _ z.property)
  rw [doubleTop_planeMatrix] at hc hd
  have hc0:=congrFun (congrFun hc (0:Fin 2)) (0:Fin 2)
  have hd0:=congrFun (congrFun hd (0:Fin 2)) (0:Fin 2)
  have hD00:D 0 0≠0:=by
    intro he;apply hθ0
    simpa [Matrix.smul_apply,smul_eq_mul,hx0,he] using hc0.symm
  have hdZ:d=0:=by
    have hh:d*D 0 0=0:=by simpa [Matrix.smul_apply,smul_eq_mul,hz0] using hd0
    exact (mul_eq_zero.mp hh).resolve_right hD00
  rw [hdZ,zero_smul] at hd
  have hp:=congrFun (congrFun hd (0:Fin 2)) (1:Fin 2)
  have hq:=congrFun (congrFun hd (1:Fin 2)) (0:Fin 2)
  exact ⟨by simpa [hz0,hz3] using hp.symm,by simpa [hz0,hz3] using hq.symm⟩

theorem two_section_exceptional (h:Conditions L θ η a b) (ha:1-a≠0) (hb:b≠0)
    (hθ:θ≠0) (hη:η≠0) (h2:2≤Module.finrank K L)
    (D:Matrix (Fin 2) (Fin 2) K)
    (hline:∀z∈L,M3Foundation.TwoTriangle.doubleTop 1 b (planeMatrix θ η z)∈K∙D):
    delta η b=0∧(θ 0=0∨θ 0+θ 1=0):=by
  have hd:delta η b=0:=by
    by_contra hn
    obtain ⟨x,hx⟩:=yz_surjective_of_two h ha hη h2 (![1,0]:Fin 2→K)
    have hx1:x.val 1=1:=congrFun hx (0:Fin 2)
    have hs:sigma θ a x.val=0:=(mul_eq_zero.mp (h.delta_eq _ x.property)).resolve_left hn
    have hL:=h.ell_eq _ x.property
    rw [hx1,mul_one,hs,mul_zero] at hL
    have hθ0:θ 0≠0:=by
      intro hz
      have hθ1:θ 1=0:=by simpa [ell,hz] using hL
      apply hθ;funext j;fin_cases j <;>assumption
    have he:θ 0*(η 0-b*η 1)=0:=(two_line_forces_pq_zero h ha hη h2 hθ0 D hline).2
    exact hn ((mul_eq_zero.mp he).resolve_left hθ0)
  refine ⟨hd,?_⟩
  by_cases hθ0:θ 0=0
  · exact Or.inl hθ0
  · right
    have hη1:η 1≠0:=by
      intro hz
      have hη0:η 0=0:=by simpa [delta,hz] using hd
      apply hη;funext j;fin_cases j <;>assumption
    have hη0:η 0≠0:=by
      have he:η 0=b*η 1:=by unfold delta at hd;linear_combination hd
      rw [he];exact mul_ne_zero hb hη1
    exact (mul_eq_zero.mp (two_line_forces_pq_zero h ha hη h2 hθ0 D hline).1).resolve_left hη0

end ColoopSection
#print axioms ColoopSection.yz_injective
#print axioms ColoopSection.dim_le_two
#print axioms ColoopSection.yz_surjective_of_two
#print axioms ColoopSection.two_line_forces_pq_zero
#print axioms ColoopSection.two_section_exceptional
end M3TwoTriangle
