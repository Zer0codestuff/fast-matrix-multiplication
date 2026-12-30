import RestrictedTape
import NativeFour
/-! Unconditional small native test bounds and the weak ordinary
literal coefficient capacities used in the repaired span-four proof. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem colAggregate_nonzero_of_nonzero (E : Submodule K (Matrix P S K))
    (hE : E≠⊥) : colAggregate E≠⊥ := by
  intro he
  apply hE
  apply le_antisymm _ bot_le
  intro C hC
  change C=0
  ext p s
  have hh : (fun p=>C p s)∈colAggregate E := Submodule.subset_span ⟨C,hC,s,rfl⟩
  rw [he,Submodule.mem_bot] at hh
  exact congrFun hh p

theorem native_one_support {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (E : Submodule K (Matrix P S K))
    (hE : supported T G E) (hd : 1≤Module.finrank K E) :
    Fintype.card Q≤G.card := by
  have hnon : E≠⊥ := by intro he; rw [he,finrank_bot] at hd; omega
  have hn := colAggregate_nonzero_of_nonzero E hnon
  have hpos : 1≤Module.finrank K (colAggregate E) := by
    by_contra he
    exact hn (Submodule.finrank_eq_zero.mp (by omega))
  exact le_trans (by simpa using Nat.mul_le_mul_left (Fintype.card Q) hpos)
    (native_col_mass h G E hE)

theorem rowAggregate_large_of_colAggregate_one (E : Submodule K (Matrix P S K))
    (hc : Module.finrank K (colAggregate E)=1) :
    Module.finrank K E≤Module.finrank K (rowAggregate E) := by
  classical
  let H := colAggregate E
  let R := rowAggregate E
  have hnon : H≠⊥ := by
    intro he
    change Module.finrank K H=1 at hc
    rw [he,finrank_bot] at hc
    omega
  obtain ⟨a,ha,ha0⟩ := (Submodule.ne_bot_iff _).mp hnon
  have hspan : K∙a=H :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
      (by rw [finrank_span_singleton ha0]; exact hc.le)
  obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord ha0
  let r : P→K := Pi.single p (a p)⁻¹
  have hr : dotProduct r a=1 := by rw [single_dotProduct,inv_mul_cancel₀ hp]
  let L := (rowApply (Q:=S) r).domRestrict E
  have hl : L.range≤R := by
    rintro v ⟨C,rfl⟩
    exact rowApply_mem_rowBank H R C.val (test_le_doubleBank E C.property) r
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro C hC
    apply Subtype.ext
    change C.val=0
    ext p' s
    have hh : (fun p=>C.val p s)∈H := (test_le_doubleBank E C.property).1 s
    rw [← hspan] at hh
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hh
    have he := congrFun (LinearMap.mem_ker.mp hC) s
    change dotProduct r (fun p=>C.val p s)=0 at he
    rw [← hk,dotProduct_smul,hr,smul_eq_mul,mul_one] at he
    rw [he,zero_smul] at hk
    exact (congrFun hk p').symm
  have hd := (LinearEquiv.ofInjective L hi).finrank_eq
  exact hd.le.trans (Submodule.finrank_mono hl)

theorem native_two_support {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (E : Submodule K (Matrix P S K))
    (hE : supported T G E) (hd : 2≤Module.finrank K E) :
    2*Fintype.card Q≤G.card := by
  by_cases hc : 2≤Module.finrank K (colAggregate E)
  · have hh := Nat.mul_le_mul_left (Fintype.card Q) hc
    rw [mul_comm (Fintype.card Q) 2] at hh
    exact hh.trans (native_col_mass h G E hE)
  have he : E≠⊥ := by intro he; rw [he,finrank_bot] at hd; omega
  have hn := colAggregate_nonzero_of_nonzero E he
  have hpos : 1≤Module.finrank K (colAggregate E) := by
    by_contra he
    exact hn (Submodule.finrank_eq_zero.mp (by omega))
  have hr := rowAggregate_large_of_colAggregate_one E (by omega)
  have hm := row_mass_to_V h G E hE
  have hv : Module.finrank K (activeV T G)≤G.card := by
    have hl := finrank_range_le_card (R:=K) (fun i : ↥G=>T.V i)
    rw [Fintype.card_coe] at hl
    exact hl
  have hh := Nat.mul_le_mul_left (Fintype.card Q) (hd.trans hr)
  rw [mul_comm (Fintype.card Q) 2] at hh
  exact hh.trans (hm.trans hv)

theorem literal_weak_caps_W [IsAlgClosed K] [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) (G : Finset I) :
    let d:=Module.finrank K (labelSpan (K:=K) T.W G)
    (d≤5→G.card≤10)∧(d≤6→G.card≤12)∧(d≤7→G.card≤15)∧(d≤8→G.card≤18) := by
  classical
  let N := labelSpan (K:=K) T.W G
  let E := normalTests N
  let G' := Finset.univ\G
  have hE : supported T G' E := by
    intro C hC i hi
    have hg : i∈G := by
      by_contra! h
      exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
    have hN : T.W i∈N := Submodule.subset_span ⟨⟨i,hg⟩,rfl⟩
    exact T.rotate.beta_zero_of_normal N C hC i hN
  have hGc : G'.card=Fintype.card I-G.card := by
    simp [G',Finset.card_sdiff]
  have hcard : G.card≤Fintype.card I := by
    simpa using Finset.card_le_card (Finset.subset_univ G)
  have hd := normalTests_finrank N
  rw [hp,hs] at hd
  change Module.finrank K E+Module.finrank K N=3*3 at hd
  change (Module.finrank K N≤5→G.card≤10)∧
    (Module.finrank K N≤6→G.card≤12)∧(Module.finrank K N≤7→G.card≤15)∧
    (Module.finrank K N≤8→G.card≤18)
  refine ⟨?_,?_,?_,?_⟩
  · intro hn
    have he := native_f_ge_four h hp hq hs G' E hE (by omega)
    omega
  · intro hn
    by_cases h3 : Module.finrank K E=3
    · have he := native_three h hp hs G' E hE h3
      rw [hq] at he
      omega
    · have he := native_f_ge_four h hp hq hs G' E hE (by omega)
      omega
  · intro hn
    have he := native_two_support h G' E hE (by omega)
    rw [hq] at he
    omega
  · intro hn
    have he := native_one_support h G' E hE (by omega)
    rw [hq] at he
    omega

#print axioms native_one_support
#print axioms native_two_support
#print axioms literal_weak_caps_W
end M3Native
