import ProductCodeColumnRank

/-! Elementary two-dimensional rank-one dyad algebra, valid in every
characteristic. A two-dimensional span of literal rank-one matrices
is either fixed in one factor or has exactly two independent
projective rank-one directions. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

abbrev Vec2 (K:Type*):=Fin 2→K
abbrev Mat2 (K:Type*):=Matrix (Fin 2) (Fin 2) K

def dyad2 (u v:Vec2 K):Mat2 K:=Matrix.vecMulVec u v

theorem dyad2_zero_iff (u v:Vec2 K):dyad2 u v=0↔u=0∨v=0:=by
  constructor
  · intro h
    by_cases hu:u=0
    · exact Or.inl hu
    · right
      obtain ⟨i,hi⟩:=Function.ne_iff.mp hu
      change u i≠0 at hi
      funext j
      have he:=congrFun (congrFun h i) j
      change u i*v j=0 at he
      exact (mul_eq_zero.mp he).resolve_left hi
  · rintro (rfl|rfl) <;>simp [dyad2,Matrix.vecMulVec_apply]

theorem dyad2_det_zero (a b:Vec2 K):(dyad2 a b).det=0:=by
  simp [dyad2,Matrix.det_fin_two,Matrix.vecMulVec_apply] <;>ring

theorem dyad2_det_pair (a b c d:Vec2 K) (s t:K):
    (s • dyad2 a b+t • dyad2 c d).det=
      s*t*(a 0*c 1-a 1*c 0)*(b 0*d 1-b 1*d 0):=by
  simp [Matrix.det_fin_two,dyad2,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;>ring

theorem pair_det_ne_of_not_span (a c:Vec2 K) (ha:a≠0) (hc:c∉K∙a):a 0*c 1-a 1*c 0≠0:=by
  intro h;apply hc
  by_cases h0:a 0=0
  · have h1:a 1≠0:=by intro he;apply ha;funext i;fin_cases i <;>assumption
    have hc0:c 0=0:=by
      have he:a 1*c 0=0:=by simpa [h0] using h
      exact (mul_eq_zero.mp he).resolve_left h1
    refine Submodule.mem_span_singleton.mpr ⟨c 1/a 1,?_⟩
    funext j;fin_cases j <;>simp [h0,hc0,Pi.smul_apply,smul_eq_mul] <;>field_simp [h1]
  · refine Submodule.mem_span_singleton.mpr ⟨c 0/a 0,?_⟩
    funext j;fin_cases j <;>simp [Pi.smul_apply,smul_eq_mul] <;>field_simp [h0] <;>linear_combination -h

theorem dyad2_left_from_span (a b c d u v:Vec2 K) (hv:v≠0) (hc:c∈K∙a)
    (hm:dyad2 u v∈Submodule.span K ({dyad2 a b,dyad2 c d}:Set (Mat2 K))):u∈K∙a:=by
  obtain ⟨s,t,he⟩:=Submodule.mem_span_pair.mp hm
  obtain ⟨q,hq⟩:=Function.ne_iff.mp hv
  change v q≠0 at hq
  have hcol:u=(v q)⁻¹ • ((s*b q) • a+(t*d q) • c):=by
    funext p
    have hh:=congrFun (congrFun he p) q
    change s*(a p*b q)+t*(c p*d q)=u p*v q at hh
    change u p=(v q)⁻¹*((s*b q)*a p+(t*d q)*c p)
    apply mul_right_cancel₀ hq
    field_simp [hq]
    linear_combination -hh
  rw [hcol]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ hc))

theorem dyad2_right_from_span (a b c d u v:Vec2 K) (hu:u≠0) (hd:d∈K∙b)
    (hm:dyad2 u v∈Submodule.span K ({dyad2 a b,dyad2 c d}:Set (Mat2 K))):v∈K∙b:=by
  obtain ⟨s,t,he⟩:=Submodule.mem_span_pair.mp hm
  obtain ⟨p,hp⟩:=Function.ne_iff.mp hu
  change u p≠0 at hp
  have hrow:v=(u p)⁻¹ • ((s*a p) • b+(t*c p) • d):=by
    funext q
    have hh:=congrFun (congrFun he p) q
    change s*(a p*b q)+t*(c p*d q)=u p*v q at hh
    change v q=(u p)⁻¹*((s*a p)*b q+(t*c p)*d q)
    apply mul_right_cancel₀ hp
    field_simp [hp]
    linear_combination -hh
  rw [hrow]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ hd))

theorem dyad2_split_lines (a b c d u v:Vec2 K) (ha:a≠0) (hb:b≠0)
    (hc:c∉K∙a) (hd:d∉K∙b)
    (hm:dyad2 u v∈Submodule.span K ({dyad2 a b,dyad2 c d}:Set (Mat2 K))):
    dyad2 u v∈K∙dyad2 a b∨dyad2 u v∈K∙dyad2 c d:=by
  obtain ⟨s,t,he⟩:=Submodule.mem_span_pair.mp hm
  have hdet:=congrArg Matrix.det he
  rw [dyad2_det_pair,dyad2_det_zero] at hdet
  have hs:t=0∨s=0:=by
    have hh: s*t=0:= (mul_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_right (pair_det_ne_of_not_span b d hb hd))).resolve_right (pair_det_ne_of_not_span a c ha hc)
    exact (mul_eq_zero.mp hh).symm
  rcases hs with rfl|rfl
  · left;exact Submodule.mem_span_singleton.mpr ⟨s,by simpa using he⟩
  · right;exact Submodule.mem_span_singleton.mpr ⟨t,by simpa using he⟩

#print axioms dyad2_zero_iff
#print axioms dyad2_det_pair
#print axioms dyad2_left_from_span
#print axioms dyad2_right_from_span
#print axioms dyad2_split_lines
end M3TwoTriangle
