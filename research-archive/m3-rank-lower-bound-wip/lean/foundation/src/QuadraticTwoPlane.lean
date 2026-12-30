import AdjacentAlgebra
import NativeFourSupport
/-! The adjacent-pivot quadratic as a product of two linear forms.
Using quotient coordinates avoids any polynomial determinant formalism. -/
namespace M3Pointcap
open M3Native
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem quotient_line_coordinates (z : V) (hz : z≠0) (hV : Module.finrank K V=3) :
    ∃ a b : V→ₗ[K] K,∃ x y : V,
      a x=1 ∧ b x=0 ∧ a y=0 ∧ b y=1 ∧
      (∀ v,a v=0 ∧ b v=0 ↔ v∈K ∙ z) := by
  classical
  let N : Submodule K V := K ∙ z
  have hd := N.finrank_quotient_add_finrank
  rw [hV,show Module.finrank K N=1 from finrank_span_singleton hz] at hd
  have hn : Module.finrank K (V⧸N)=2 := by omega
  let B := Module.finBasisOfFinrankEq K (V⧸N) hn
  let a := (B.coord 0).comp N.mkQ
  let b := (B.coord 1).comp N.mkQ
  obtain ⟨x,hx⟩ := N.mkQ_surjective (B 0)
  obtain ⟨y,hy⟩ := N.mkQ_surjective (B 1)
  refine ⟨a,b,x,y,by simp [a,hx],by simp [b,hx],by simp [a,hy],by simp [b,hy],?_⟩
  intro v
  constructor
  · rintro ⟨ha,hb⟩
    have he : B.repr (N.mkQ v)=0 := by
      ext i
      fin_cases i
      · exact ha
      · exact hb
    have hz' : N.mkQ v=0 := B.repr.injective (by simpa using he)
    have hm := LinearMap.mem_ker.mpr hz'
    rwa [Submodule.ker_mkQ] at hm
  · intro hm
    have hh : N.mkQ v=0 := LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
    simp [a,b,hh]

def mixedQuad (a b : V→ₗ[K] K) (T : V→ₗ[K] V) (v w : V) : K :=
  a v*b (T w)-b v*a (T w)

def projectiveQuad (a b : V→ₗ[K] K) (T : V→ₗ[K] V) (v : V) : K := mixedQuad a b T v v

/-- A genuine adjacent-pivot difference cannot yield the identically
zero quotient quadratic. -/
theorem adjacent_quad_nonzero (a b : V→ₗ[K] K) (T : V≃ₗ[K] V) (x y k z : V)
    (hax : a x=1) (hbx : b x=0) (hay : a y=0) (hby : b y=1)
    (hker : ∀ v,a v=0 ∧ b v=0 ↔ v∈K ∙ z)
    (hk : k∉K ∙ z) (hTk : T k∈K ∙ z) : ∃ v,projectiveQuad a b T.toLinearMap v≠0 := by
  by_contra! hzero
  have hdet (v : V) : a v*(b.comp T.toLinearMap) v=b v*(a.comp T.toLinearMap) v :=
    sub_eq_zero.mp (hzero v)
  obtain ⟨c,hc⟩ := two_coord_LLD a b (a.comp T.toLinearMap) (b.comp T.toLinearMap) x y hax hbx hay hby hdet
  have hc0 : c≠0 := by
    intro he
    have hh := (hc (T.symm x)).1
    change a (T (T.symm x))=c*a (T.symm x) at hh
    rw [T.apply_symm_apply,hax,he,zero_mul] at hh
    exact one_ne_zero hh
  have h := (hker (T k)).mpr hTk
  have hck := hc k
  change a (T k)=c*a k ∧ b (T k)=c*b k at hck
  apply hk
  apply (hker k).mp
  exact ⟨(mul_eq_zero.mp (hck.1.symm.trans h.1)).resolve_left hc0,
    (mul_eq_zero.mp (hck.2.symm.trans h.2)).resolve_left hc0⟩

/-- The adjacent pivot difference lies in the line killed by both quotient
coordinates. Any two nonzero scalings of v and T v therefore force q(v)=0. -/
theorem adjacent_quad_of_line_difference (a b : V→ₗ[K] K) (T : V→ₗ[K] V)
    (v : V) (c d : K) (hc : c≠0) (hd : d≠0)
    (ha : a (c • v-d • T v)=0) (hb : b (c • v-d • T v)=0) :
    projectiveQuad a b T v=0 := by
  simp only [map_sub,map_smul,smul_eq_mul] at ha hb
  have he : d*projectiveQuad a b T v=0 := by
    simp only [projectiveQuad,mixedQuad]
    linear_combination b v*ha-a v*hb
  exact (mul_eq_zero.mp he).resolve_left hd

/-- Three projectively distinct directions spanning a plane suffice to
force the bilinear quadratic to vanish on the entire plane. -/
theorem quad_zero_plane (a b : V→ₗ[K] K) (T : V→ₗ[K] V) (x y : V) (s t : K)
    (hs : s≠0) (ht : t≠0)
    (hx : projectiveQuad a b T x=0) (hy : projectiveQuad a b T y=0)
    (hxy : projectiveQuad a b T (s • x+t • y)=0) :
    ∀ v∈(K ∙ x)⊔(K ∙ y),projectiveQuad a b T v=0 := by
  have hc : s*t*(mixedQuad a b T x y+mixedQuad a b T y x)=0 := by
    simp only [projectiveQuad,mixedQuad,map_add,map_smul,smul_eq_mul] at hx hy hxy ⊢
    linear_combination hxy-s^2*hx-t^2*hy
  have hc' := (mul_eq_zero.mp hc).resolve_left (mul_ne_zero hs ht)
  intro v hv
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hw
  simp only [projectiveQuad,mixedQuad,map_add,map_smul,smul_eq_mul] at hx hy hc' ⊢
  linear_combination c^2*hx+d^2*hy+c*d*hc'

/-- If a nonzero homogeneous quadratic of the indicated bilinear form
vanishes on a genuine physical plane, its zero locus is a union of two
linear hyperplanes, in every characteristic. -/
theorem quad_two_linear_factors (a b : V→ₗ[K] K) (T : V→ₗ[K] V)
    (H : Submodule K V) (hH : Module.finrank K H=2) (hV : Module.finrank K V=3)
    (hzero : ∀ v∈H,projectiveQuad a b T v=0)
    (hnz : ∃ v,projectiveQuad a b T v≠0) :
    ∃ f g : V→ₗ[K] K,f≠0 ∧ g≠0 ∧ f.ker=H ∧
      ∀ v,projectiveQuad a b T v=f v*g v := by
  classical
  have hlt : H<⊤ := lt_of_le_of_ne le_top (fun he=>by rw [he,finrank_top,hV] at hH; omega)
  obtain ⟨c,hc,hcn⟩ := exists_mem_notMem_of_lt hlt
  obtain ⟨f,hfc,hHf⟩ := Submodule.exists_le_ker_of_notMem hcn
  have hf : f≠0 := fun he=>hfc (LinearMap.congr_fun he c)
  have hker : f.ker=H := by
    symm; apply Submodule.eq_of_le_of_finrank_le hHf
    have hd := nonzeroForm_ker_finrank f hf
    rw [hV] at hd
    omega
  let c' := (f c)⁻¹ • c
  have hc' : f c'=1 := by simp [c',map_smul,smul_eq_mul,hfc]
  let g := (b (T c')) • a-(a (T c')) • b+(a c') • (b.comp T)-(b c') • (a.comp T)-projectiveQuad a b T c' • f
  have hprod (v : V) : projectiveQuad a b T v=f v*g v := by
    have hvker : v-f v • c'∈f.ker := by
      apply LinearMap.mem_ker.mpr
      simp [map_sub,map_smul,smul_eq_mul,hc']
    have hv := hzero _ (hker ▸ hvker)
    simp only [projectiveQuad,mixedQuad,map_sub,map_smul,smul_eq_mul] at hv
    change a v*b (T v)-b v*a (T v)=f v*((b (T c'))*a v-(a (T c'))*b v+
      (a c')*b (T v)-(b c')*a (T v)-(a c'*b (T c')-b c'*a (T c'))*f v)
    linear_combination hv
  have hg : g≠0 := by
    obtain ⟨v,hv⟩ := hnz
    intro he
    exact hv (by rw [hprod,he]; simp)
  exact ⟨f,g,hf,hg,hker,hprod⟩

#print axioms quotient_line_coordinates
#print axioms adjacent_quad_nonzero
#print axioms adjacent_quad_of_line_difference
#print axioms quad_zero_plane
#print axioms quad_two_linear_factors
end M3Pointcap
