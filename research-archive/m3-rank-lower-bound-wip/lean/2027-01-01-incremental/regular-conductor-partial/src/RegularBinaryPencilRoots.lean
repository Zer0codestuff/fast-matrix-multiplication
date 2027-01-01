import RegularDyadNormal
/-! A binary matrix pencil whose determinant vanishes on three
projectively distinct nonzero parameter directions is singular
identically, by its quadratic determinant expansion. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K:Type*} [Field K]

theorem fin2_two_direction_span (x y:Fin 2→K) (hx:x≠0) (hy:y∉K∙x) : (K∙x)⊔(K∙y)=⊤:=by
  have hLI:LinearIndependent K ![x,y]:=by
    rw [LinearIndependent.pair_iff' hx]
    intro t ht
    exact hy (Submodule.mem_span_singleton.mpr ⟨t,ht⟩)
  have he:Submodule.span K (Set.range ![x,y])=(K∙x)⊔(K∙y):=by
    rw [←Submodule.span_union]
    congr 1
    ext z
    simp [Fin.exists_fin_two]
  have hd:Module.finrank K ↥((K∙x)⊔(K∙y))=2:=by rw [←he,finrank_span_eq_card hLI,Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hd])

theorem fin2_two_direction_coordinates (x y:Fin 2→K) (hx:x≠0) (hy:y∉K∙x) (z:Fin 2→K) :
    ∃ s t:K,z=s•x+t•y:=by
  have hh:z∈(K∙x)⊔(K∙y):=by rw [fin2_two_direction_span x y hx hy];trivial
  obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp hh
  obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp ha
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hb
  exact ⟨s,t,by rw [hs,ht,hab]⟩

def binaryDetMixed (A B:Matrix (Fin 2) (Fin 2) K):K:=A 0 0*B 1 1+B 0 0*A 1 1-A 0 1*B 1 0-B 0 1*A 1 0

theorem binary_det_expand (A B:Matrix (Fin 2) (Fin 2) K) (s t:K) :
    Matrix.det (s•A+t•B)=s^2*A.det+s*t*binaryDetMixed A B+t^2*B.det:=by
  simp [Matrix.det_fin_two,binaryDetMixed,smul_eq_mul,Matrix.smul_apply,Matrix.add_apply]
  ring

theorem binary_pencil_three_roots (F:(Fin 2→K)→ₗ[K]Matrix (Fin 2) (Fin 2) K)
    (x y z:Fin 2→K) (hx:x≠0) (hy:y∉K∙x) (hz0:z∉K∙x) (hz1:z∉K∙y)
    (h0:(F x).det=0) (h1:(F y).det=0) (h2:(F z).det=0):∀ w,(F w).det=0:=by
  obtain ⟨s,t,he⟩:=fin2_two_direction_coordinates x y hx hy z
  have hs:s≠0:=by
    intro h;rw [h,zero_smul,zero_add] at he
    exact hz1 (Submodule.mem_span_singleton.mpr ⟨t,he.symm⟩)
  have ht:t≠0:=by
    intro h;rw [h,zero_smul,add_zero] at he
    exact hz0 (Submodule.mem_span_singleton.mpr ⟨s,he.symm⟩)
  rw [he,map_add,map_smul,map_smul,binary_det_expand,h0,h1,mul_zero,mul_zero,zero_add,add_zero] at h2
  have hMix:binaryDetMixed (F x) (F y)=0:=(mul_eq_zero.mp h2).resolve_left (mul_ne_zero hs ht)
  intro w
  obtain ⟨u,v,hw⟩:=fin2_two_direction_coordinates x y hx hy w
  rw [hw,map_add,map_smul,map_smul,binary_det_expand,h0,h1,hMix]
  ring

#print axioms fin2_two_direction_coordinates
#print axioms binary_pencil_three_roots
end M3Atoms
