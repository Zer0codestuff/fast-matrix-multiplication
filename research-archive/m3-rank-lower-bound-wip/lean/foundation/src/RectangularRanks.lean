import RectangularCodes
import TapeOperations
/-! Actual numerical tensor-rank lower bounds for the core rectangular
formats. All fields of infinite cardinality initially; finite fields can
be extended without changing the tape length. -/
open scoped BigOperators
namespace M3Conductor
variable {K I : Type*} [Field K] [Fintype I]

def dotLin : (I → K) →ₗ[K] Module.Dual K (I → K) where
  toFun a :=
    { toFun := dotProduct a
      map_add' b c := by simp [dotProduct_add]
      map_smul' t b := by simp [dotProduct_smul,smul_eq_mul] }
  map_add' a b := by ext c; simp [add_dotProduct]
  map_smul' t a := by ext c; simp [smul_dotProduct,smul_eq_mul]

theorem dotLin_injective : Function.Injective (dotLin : (I → K) →ₗ[K] Module.Dual K (I → K)) := by
  classical
  intro a b h
  funext i
  have he := LinearMap.congr_fun h (Pi.single i (1 : K))
  simpa [dotLin,dotProduct_single] using he

theorem dot_orth_dim (A B : Submodule K (I → K))
    (h : ∀ a ∈ A, ∀ b ∈ B, dotProduct a b = 0) :
    Module.finrank K A + Module.finrank K B ≤ Fintype.card I := by
  have hle : A.map (dotLin : (I → K) →ₗ[K] Module.Dual K (I → K)) ≤ B.dualAnnihilator := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hf
    exact (Submodule.mem_dualAnnihilator (dotLin a)).2 (fun b hb => h a ha b hb)
  have hi := (Submodule.equivMapOfInjective _ dotLin_injective A).finrank_eq
  have hd := Submodule.finrank_mono hle
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq B
  rw [Module.finrank_fintype_fun_eq_card] at he
  omega

def pairCond (N : Submodule K (I → K)) (x : I → K) :
    Submodule K (I → K) := N ⊓ N.comap (diagMul x)

def pairPhi (N : Submodule K (I → K)) (x : I → K) :
    (N × N) →ₗ[K] (I → K) :=
  N.subtype.comp (LinearMap.fst K N N) -
    (diagMul x).comp (N.subtype.comp (LinearMap.snd K N N))

def pairCondEquiv (N : Submodule K (I → K)) (x : I → K) :
    pairCond N x ≃ₗ[K] (pairPhi N x).ker where
  toFun d := ⟨(⟨x*d.val,d.property.2⟩,⟨d,d.property.1⟩),by
    apply LinearMap.mem_ker.mpr
    change x*d.val-x*d.val=0
    exact sub_self _⟩
  invFun t := ⟨t.val.2.val,by
    have hh := LinearMap.mem_ker.mp t.property
    change t.val.1.val - x*t.val.2.val = 0 at hh
    exact ⟨t.val.2.property,by
      change x*t.val.2.val ∈ N
      rw [← sub_eq_zero.mp hh]
      exact t.val.1.property⟩⟩
  left_inv d := by apply Subtype.ext; rfl
  right_inv t := by
    apply Subtype.ext
    have hh := LinearMap.mem_ker.mp t.property
    change t.val.1.val-x*t.val.2.val=0 at hh
    apply Prod.ext
    · apply Subtype.ext; exact (sub_eq_zero.mp hh).symm
    · apply Subtype.ext; rfl
  map_add' a b := by apply Subtype.ext; ext <;> simp [mul_add]
  map_smul' a b := by apply Subtype.ext; ext <;> simp [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem pairCond_eq_conductor_span (N : Submodule K (I → K)) (x : I → K) :
    pairCond N x = conductor N (Submodule.span K ({1,x} : Set (I → K))) := by
  have h := tripleCond_eq_conductor_span N x (0 : I → K)
  have hL : tripleCond N x (0 : I → K) = pairCond N x := by
    ext d
    change (d ∈ N ∧ x*d ∈ N ∧ 0*d ∈ N) ↔ (d ∈ N ∧ x*d ∈ N)
    simp
  rw [hL] at h
  rw [h]
  congr 1
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.zero_mem _
  · apply Submodule.span_mono
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha ⊢
    tauto

theorem pair_conductor_inequality (N B : Submodule K (I → K)) (x : I → K)
    (h : ∀ n ∈ N, ∀ b ∈ B, dotProduct n b=0 ∧ dotProduct n (x*b)=0) :
    2 * Module.finrank K N + Module.finrank K B ≤
      Fintype.card I + Module.finrank K (pairCond N x) := by
  have hr := LinearMap.finrank_range_add_finrank_ker (pairPhi N x)
  rw [← (pairCondEquiv N x).finrank_eq,Module.finrank_prod] at hr
  have ho : ∀ a ∈ (pairPhi N x).range, ∀ b ∈ B, dotProduct a b=0 := by
    intro a ha b hb
    obtain ⟨t,rfl⟩ := ha
    change dotProduct (t.1.val-x*t.2.val) b = 0
    have hm : dotProduct (x*t.2.val) b = dotProduct t.2.val (x*b) := by
      simp only [dotProduct,Pi.mul_apply]
      congr 1; funext i; ring
    rw [sub_dotProduct,hm,(h _ t.1.property b hb).1,(h _ t.2.property b hb).2,sub_self]
  have hd := dot_orth_dim _ _ ho
  omega

end M3Conductor
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K] [Infinite K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S]

private theorem one_ne_zero_of_mask_dim (T : MatrixTape K P Q S I) (eta : Q → K)
    (h : 0 < Module.finrank K (T.maskSpace eta)) : (1 : I → K) ≠ 0 := by
  have hm := Submodule.finrank_le (T.maskSpace eta)
  have hI : 0 < Fintype.card I := by
    rw [Module.finrank_fintype_fun_eq_card] at hm
    omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hI
  intro he
  exact one_ne_zero (congrFun he i)

private theorem norm_eta_exists (T : MatrixTape K P Q S I) (h : T.BrentExact)
    (hU : ∀ i,T.U i ≠ 0) :
    ∃ eta : Q → K, eta ≠ 0 ∧ ∃ T' : MatrixTape K P Q S I,
      T'.BrentExact ∧ (1 : I → K) ∈ T'.maskSpace eta ∧
      ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
        (∀ i, T'.maskLin eta u i * T'.beta B i = 0) → B=0 := by
  have hb : (⊥ : Submodule K (Q → K)) ≠ ⊤ := bot_ne_top
  obtain ⟨eta,u,c,he,_,_,hT,h1,hzero⟩ :=
    h.exists_normalized_mask hU (fun _ : Unit => (⊥ : Submodule K (Q → K))) (fun _ => hb)
  refine ⟨eta,?_,T.rescaleU c,hT,⟨u,funext h1⟩,hzero⟩
  intro h0
  apply he ()
  simp [h0]

theorem MatrixTape.BrentExact.rect323_nonzeroU
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (hU : ∀ i,T.U i ≠ 0)
    (hp : Fintype.card P = 3) (hq : Fintype.card Q = 2)
    (hs : Fintype.card S = 3) : 15 ≤ Fintype.card I := by
  obtain ⟨eta,heta,T',h',h1,hzero⟩ := norm_eta_exists T h hU
  let M := T'.maskSpace eta
  let N := T'.testCode
  let B := T'.zeroBetaCode eta
  have hm : Module.finrank K M = 3 := (h'.finrank_maskSpace eta heta).trans hp
  have hn : Module.finrank K N = 9 := by simpa [N,hp,hs] using h'.finrank_testCode
  have hb : Module.finrank K B = 3 := by
    have he := h'.finrank_zeroBetaCode eta heta
    rw [hq,hs] at he
    change Module.finrank K B + 3 = 3*2 at he
    omega
  obtain ⟨x,hx,y,hy,hM⟩ := span_three_of_finrank_three M h1
    (one_ne_zero_of_mask_dim T' eta (by change 0 < Module.finrank K M; omega)) hm
  have ho : ∀ n ∈ N, ∀ b ∈ B, dotProduct n b=0 ∧ dotProduct n (x*b)=0 ∧ dotProduct n (y*b)=0 := by
    intro n hn b hb
    have hh := h'.zeroBeta_orth eta n hn b hb
    exact ⟨by simpa using hh 1 h1, hh x hx,hh y hy⟩
  have hd := two_conductor_inequality N B x y ho
  rw [tripleCond_eq_conductor_span N x y,tripleCond_eq_conductor_span B x y,← hM] at hd
  have hz := h'.zeroBeta_conductor_hopf eta heta hp hb h1 hzero
  change Module.finrank K (conductor B M) ≤ 1 at hz
  have hde := Submodule.finrank_mono
    (conductor_le_productSpan_of_one (N := N) h1)
  change Module.finrank K (conductor N M) ≤ Module.finrank K (productSpan M (conductor N M)) at hde
  have hbnd := h'.physical_bound eta heta
  rw [hp,hq,hs] at hbnd
  change 3*3+(2-1)*Module.finrank K (productSpan M (conductor N M)) ≤ Fintype.card I at hbnd
  omega

theorem MatrixTape.BrentExact.rect223_nonzeroU
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (hU : ∀ i,T.U i ≠ 0)
    (hp : Fintype.card P = 2) (hq : Fintype.card Q = 2)
    (hs : Fintype.card S = 3) : 11 ≤ Fintype.card I := by
  obtain ⟨eta,heta,T',h',h1,hzero⟩ := norm_eta_exists T h hU
  let M := T'.maskSpace eta
  let N := T'.testCode
  let B := T'.zeroBetaCode eta
  have hm : Module.finrank K M = 2 := (h'.finrank_maskSpace eta heta).trans hp
  have hn : Module.finrank K N = 6 := by simpa [N,hp,hs] using h'.finrank_testCode
  have hb : Module.finrank K B = 3 := by
    have he := h'.finrank_zeroBetaCode eta heta
    rw [hq,hs] at he
    change Module.finrank K B + 3 = 3*2 at he
    omega
  obtain ⟨x,hx,hM⟩ := span_two_of_finrank_two M h1
    (one_ne_zero_of_mask_dim T' eta (by change 0 < Module.finrank K M; omega)) hm
  have ho : ∀ n ∈ N, ∀ b ∈ B, dotProduct n b=0 ∧ dotProduct n (x*b)=0 := by
    intro n hn b hb
    have hh := h'.zeroBeta_orth eta n hn b hb
    exact ⟨by simpa using hh 1 h1,hh x hx⟩
  have hd := pair_conductor_inequality N B x ho
  rw [pairCond_eq_conductor_span N x,← hM] at hd
  have hde := Submodule.finrank_mono
    (conductor_le_productSpan_of_one (N := N) h1)
  change Module.finrank K (conductor N M) ≤ Module.finrank K (productSpan M (conductor N M)) at hde
  have hbnd := h'.physical_bound eta heta
  rw [hp,hq,hs] at hbnd
  change 2*3+(2-1)*Module.finrank K (productSpan M (conductor N M)) ≤ Fintype.card I at hbnd
  omega

theorem MatrixTape.BrentExact.rect323
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P = 3) (hq : Fintype.card Q = 2)
    (hs : Fintype.card S = 3) : 15 ≤ Fintype.card I := by
  classical
  let G := Finset.univ.filter (fun i => T.U i ≠ 0)
  have hG := h.onFinset G (by
    intro i hi p q q' s s' p'
    have he : T.U i = 0 := by simpa [G] using hi
    simp [he])
  have hl := hG.rect323_nonzeroU (fun i => (Finset.mem_filter.mp i.property).2) hp hq hs
  rw [Fintype.card_coe] at hl
  exact le_trans hl (Finset.card_le_univ _)

theorem MatrixTape.BrentExact.rect223
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P = 2) (hq : Fintype.card Q = 2)
    (hs : Fintype.card S = 3) : 11 ≤ Fintype.card I := by
  classical
  let G := Finset.univ.filter (fun i => T.U i ≠ 0)
  have hG := h.onFinset G (by
    intro i hi p q q' s s' p'
    have he : T.U i = 0 := by simpa [G] using hi
    simp [he])
  have hl := hG.rect223_nonzeroU (fun i => (Finset.mem_filter.mp i.property).2) hp hq hs
  rw [Fintype.card_coe] at hl
  exact le_trans hl (Finset.card_le_univ _)

#print axioms M3Conductor.dot_orth_dim
#print axioms M3Conductor.pair_conductor_inequality
#print axioms MatrixTape.BrentExact.rect323
#print axioms MatrixTape.BrentExact.rect223
end M3Foundation
