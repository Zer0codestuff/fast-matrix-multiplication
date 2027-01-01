import RegularDyadNormal
/-! A singular nonzero binary normal has exactly two rulings: one
fixed left line and one fixed right direction.  The regular alternative
is the all-characteristic projectivity already treated. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K P J:Type*} [Field K] [Fintype P] [Fintype J]

theorem singular_normal_rulings (H:Submodule K (P→K)) (hd:Module.finrank K H=2)
    (n:H→ₗ[K](Fin 2→K)) (hn:n≠0) (hni:¬Function.Injective n) :
    ∃ a0:H, a0≠0∧∃ b0:Fin 2→K,b0≠0∧
      ∀ (a:H) (b:Fin 2→K),dotProduct (n a) b=0→(a.val∈K∙a0.val∨b∈K∙b0) := by
  have hk:n.ker≠⊥:=fun he=>hni (LinearMap.ker_eq_bot.mp he)
  have hr:n.range≠⊥:=fun he=>hn (LinearMap.range_eq_bot.mp he)
  have hK0:0<Module.finrank K n.ker:=Nat.pos_of_ne_zero (fun he=>hk (Submodule.finrank_eq_zero.mp he))
  have hR0:0<Module.finrank K n.range:=Nat.pos_of_ne_zero (fun he=>hr (Submodule.finrank_eq_zero.mp he))
  have hsum:=n.finrank_range_add_finrank_ker
  rw [hd] at hsum
  have hK:Module.finrank K n.ker=1:=by omega
  have hR:Module.finrank K n.range=1:=by omega
  obtain ⟨a0,haK,ha0⟩:=(Submodule.ne_bot_iff _).mp hk
  obtain ⟨r,hrR,hr0⟩:=(Submodule.ne_bot_iff _).mp hr
  have hKeq:K∙a0=n.ker:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr haK) (by rw [hK,finrank_span_singleton ha0])
  have hReq:K∙r=n.range:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hrR) (by rw [hR,finrank_span_singleton hr0])
  let b0:Fin 2→K:=![r 1,-r 0]
  have hb0:b0≠0:=by
    intro hz;apply hr0;funext i;fin_cases i
    · have h:=congrFun hz 1;simpa [b0] using h
    · have h:=congrFun hz 0;simpa [b0] using h
  have hb:dotProduct r b0=0:=by simp [dotProduct,Fin.sum_univ_two,b0];ring
  refine ⟨a0,ha0,b0,hb0,fun a b hab=>?_⟩
  by_cases ha:n a=0
  · left
    have hh:a∈n.ker:=ha
    rw [←hKeq] at hh
    obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp hh
    exact Submodule.mem_span_singleton.mpr ⟨s,congrArg Subtype.val hs⟩
  · right
    have hh:n a∈n.range:=⟨a,rfl⟩
    rw [←hReq] at hh
    obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp hh
    have hs0:s≠0:=by intro he;rw [he,zero_smul] at hs;exact ha hs.symm
    rw [←hs,smul_dotProduct,smul_eq_mul] at hab
    exact fin2_common_annihilator_line r b b0 hr0 hb0 ((mul_eq_zero.mp hab).resolve_left hs0) hb

theorem dyad_plane_projectivity_or_rulings (H:Submodule K (P→K)) (hd:Module.finrank K H=2)
    (a:J→P→K) (b:J→Fin 2→K) (ha:∀ j,a j∈H)
    (hL:Module.finrank K (dyadTwoBank a b)≤3) :
    (∀ i j,a i≠0→a j≠0→b i≠0→b j≠0→(a i∈K∙a j↔b i∈K∙b j)) ∨
    ∃ a0:P→K,a0≠0∧∃ b0:Fin 2→K,b0≠0∧∀ j,a j∈K∙a0∨b j∈K∙b0 := by
  obtain ⟨n,hn,hN⟩:=dyad_plane_normal H hd a b ha hL
  by_cases hi:Function.Injective n
  · left
    intro i j hai haj hbi hbj
    exact injective_normal_projectivity H n hi ⟨a i,ha i⟩ ⟨a j,ha j⟩ (b i) (b j)
      (fun he=>hai (congrArg Subtype.val he)) (fun he=>haj (congrArg Subtype.val he)) hbi hbj (hN i) (hN j)
  · right
    obtain ⟨a0,ha0,b0,hb0,hR⟩:=singular_normal_rulings H hd n hn hi
    exact ⟨a0.val,fun he=>ha0 (Subtype.ext he),b0,hb0,fun j=>hR ⟨a j,ha j⟩ (b j) (hN j)⟩

#print axioms singular_normal_rulings
#print axioms dyad_plane_projectivity_or_rulings
end M3Atoms
