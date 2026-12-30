import NativeBank
/-! Exact native slice rank and dimensions of its two held banks. -/
open scoped BigOperators
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def rowAggregate (E : Submodule K (Matrix P S K)) :
    Submodule K (S → K) :=
  colAggregate (E.map (Matrix.transposeLinearEquiv P S K K).toLinearMap)

def activeV (T : MatrixTape K P Q S I) (G : Finset I) :
    Submodule K (Matrix Q S K) :=
  Submodule.span K (Set.range fun i : {i // i ∈ G} => T.V i)

theorem transpose_gamma (T : MatrixTape K P Q S I) (C : Matrix P S K) (i : I) :
    T.reverse.rotate.gamma C.transpose i = T.gamma C i := by
  simp only [MatrixTape.gamma,MatrixTape.reverse,MatrixTape.rotate,Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem row_mass_to_V {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (E : Submodule K (Matrix P S K))
    (hE : supported T G E) :
    Fintype.card Q * Module.finrank K (rowAggregate E) ≤
      Module.finrank K (activeV T G) := by
  let tr := (Matrix.transposeLinearEquiv P S K K : Matrix P S K ≃ₗ[K] Matrix S P K).toLinearMap
  have hE' : supported T.reverse.rotate G (E.map tr) := by
    intro C hC i hi
    obtain ⟨C',hC',rfl⟩ := Submodule.mem_map.mp hC
    change T.reverse.rotate.gamma C'.transpose i = 0
    rw [transpose_gamma]
    exact hE C' hC' i hi
  have hm := Submodule.finrank_mono (columnBank_le_activeU h.reverse.rotate G (E.map tr) hE')
  rw [columnBank_finrank] at hm
  have he : activeU T.reverse.rotate G =
      (activeV T G).map (Matrix.transposeLinearEquiv Q S K K).toLinearMap := by
    unfold activeU activeV
    rw [Submodule.map_span]
    congr 1
    ext W
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨T.V i,⟨i,rfl⟩,rfl⟩
    · rintro ⟨V,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  rw [he,← (Submodule.equivMapOfInjective _
    (Matrix.transposeLinearEquiv Q S K K).injective (activeV T G)).finrank_eq] at hm
  exact hm

theorem col_mass_to_U {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (E : Submodule K (Matrix P S K))
    (hE : supported T G E) :
    Fintype.card Q * Module.finrank K (colAggregate E) ≤
      Module.finrank K (activeU T G) := by
  have hm := Submodule.finrank_mono (columnBank_le_activeU h G E hE)
  rw [columnBank_finrank] at hm
  exact hm

def mulLeftLin (C : Matrix P S K) : Matrix S Q K →ₗ[K] Matrix P Q K where
  toFun B := C*B
  map_add' A B := Matrix.mul_add C A B
  map_smul' a B := by simp [Matrix.mul_smul]

theorem mulLeftLin_range (C : Matrix P S K) :
    (mulLeftLin (Q := Q) C).range = columnBank (Q := Q) C.mulVecLin.range := by
  ext M
  constructor
  · rintro ⟨B,rfl⟩ q
    exact ⟨fun s => B s q,rfl⟩
  · intro hM
    choose v hv using hM
    refine ⟨fun s q => v q s,?_⟩
    ext p q
    exact congrFun (hv q) p

theorem mulLeftLin_finrank (C : Matrix P S K) :
    Module.finrank K (mulLeftLin (Q := Q) C).range =
    Fintype.card Q * Module.finrank K C.mulVecLin.range := by
  rw [mulLeftLin_range,columnBank_finrank]

section GenericBanks
variable {J X Y Z : Type*} [Fintype J] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

def bankMap (u : J → X) : (J → K) →ₗ[K] X where
  toFun a := ∑ j, a j • u j
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' t a := by simp [Pi.smul_apply,smul_smul,Finset.smul_sum]

theorem bankMap_range (u : J → X) : (bankMap u).range = Submodule.span K (Set.range u) := by
  classical
  apply le_antisymm
  · rintro x ⟨a,rfl⟩
    exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    refine ⟨Pi.single j 1,?_⟩
    change (∑ i, (Pi.single j (1 : K) : J → K) i • u i) = u j
    simp [Pi.single_apply,ite_smul]

theorem weighted_span (u : J → X) (a : J → K) (ha : ∀ j,a j≠0) :
    Submodule.span K (Set.range fun j => a j • u j) = Submodule.span K (Set.range u) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro x ⟨j,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · rintro x ⟨j,rfl⟩
    have h := Submodule.smul_mem (Submodule.span K (Set.range fun j => a j • u j))
      (a j)⁻¹ (Submodule.subset_span ⟨j,rfl⟩)
    simpa [smul_smul,ha j] using h

theorem sylvester_dim [Module.Finite K X] [Module.Finite K Y] [Module.Finite K Z]
    (f : X →ₗ[K] Y) (g : Y →ₗ[K] Z) :
    Module.finrank K f.range + Module.finrank K g.range ≤
      Module.finrank K Y + Module.finrank K (g.comp f).range := by
  let g' := g.domRestrict f.range
  have hker : g'.ker.map f.range.subtype ≤ g.ker := by
    rintro y ⟨x,hx,rfl⟩
    exact hx
  have hk := Submodule.finrank_mono hker
  rw [← (Submodule.equivMapOfInjective _ Subtype.val_injective g'.ker).finrank_eq] at hk
  have hr : g'.range = (g.comp f).range := by
    ext z
    constructor
    · rintro ⟨⟨y,x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨f x,⟨x,rfl⟩⟩,rfl⟩
  have hd := LinearMap.finrank_range_add_finrank_ker g'
  rw [hr] at hd
  have hg := LinearMap.finrank_range_add_finrank_ker g
  omega

end GenericBanks

/-- Coefficients on the retained set: the transpose of its literal V-bank. -/
def betaRestrict (T : MatrixTape K P Q S I) (G : Finset I) :
    Matrix S Q K →ₗ[K] ({i // i ∈ G} → K) where
  toFun B i := T.beta B i
  map_add' B C := by
    funext i
    exact congrFun (T.betaLin.map_add B C) i
  map_smul' a B := by
    funext i
    exact congrFun (T.betaLin.map_smul a B) i

def traceLinearMap : Matrix S Q K →ₗ[K] Module.Dual K (Matrix Q S K) where
  toFun := tracePairLin
  map_add' B C := by ext A; simp [tracePairLin,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a B := by
    ext A
    simp [tracePairLin,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem traceLinearMap_surjective :
    Function.Surjective (traceLinearMap : Matrix S Q K →ₗ[K] Module.Dual K (Matrix Q S K)) := by
  have hi : Function.Injective (traceLinearMap : Matrix S Q K →ₗ[K] Module.Dual K (Matrix Q S K)) :=
    tracePairLin_injective
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi
  simp [Module.finrank_matrix,Module.finrank_self,mul_comm]

theorem betaRestrict_in_bank_dual (T : MatrixTape K P Q S I) (G : Finset I) :
    dotLin.comp (betaRestrict T G) =
      (bankMap (fun i : {i // i ∈ G} => T.V i)).dualMap.comp traceLinearMap := by
  ext B a
  change dotProduct (fun i : {i // i ∈ G} => T.beta B i) a =
    tracePairLin B (∑ i : {i // i ∈ G}, a i • T.V i)
  rw [map_sum]
  simp only [dotProduct,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  change tracePairLin B (T.V i) * a i = a i * tracePairLin B (T.V i)
  ring

theorem betaRestrict_finrank (T : MatrixTape K P Q S I) (G : Finset I) :
    Module.finrank K (betaRestrict T G).range = Module.finrank K (activeV T G) := by
  have he := congrArg LinearMap.range (betaRestrict_in_bank_dual T G)
  rw [LinearMap.range_comp,LinearMap.range_comp,
    LinearMap.range_eq_top.mpr traceLinearMap_surjective,Submodule.map_top] at he
  have hi := (Submodule.equivMapOfInjective _ dotLin_injective (betaRestrict T G).range).finrank_eq
  rw [he,LinearMap.finrank_range_dualMap_eq_finrank_range,bankMap_range] at hi
  exact hi

noncomputable def activeSlice (T : MatrixTape K P Q S I) (C : Matrix P S K) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => T.gamma C i ≠ 0)

/-- For an exact slice, the two literal-bank dimensions can exceed its
native matrix rank only by the number of active labels. -/
theorem native_slice_sylvester {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (C : Matrix P S K) :
    let G := activeSlice T C
    Module.finrank K (activeU T G) + Module.finrank K (activeV T G) ≤
      G.card + Fintype.card Q * Module.finrank K C.mulVecLin.range := by
  classical
  dsimp only
  let G := activeSlice T C
  let f := betaRestrict T G
  let g : ({i // i ∈ G} → K) →ₗ[K] Matrix P Q K := bankMap (fun i : {i // i ∈ G} => T.gamma C i • T.U i)
  have hg : g.range = activeU T G := by
    change (bankMap _).range = _
    rw [bankMap_range,weighted_span (fun i : {i // i ∈ G} => T.U i)
      (fun i => T.gamma C i) (fun i => (Finset.mem_filter.mp i.property).2)]
    rfl
  have hf := betaRestrict_finrank T G
  have hn : g.comp f = mulLeftLin (Q := Q) C := by
    apply LinearMap.ext
    intro B
    change (∑ i : {i // i ∈ G}, T.beta B i • (T.gamma C i • T.U i)) = C*B
    simp_rw [smul_smul]
    rw [← h.mul_cycleCB C B]
    calc
      (∑ i : {i // i ∈ G}, (T.beta B i * T.gamma C i) • T.U i) =
          ∑ i ∈ G, (T.beta B i * T.gamma C i) • T.U i :=
        (Finset.sum_subtype G (fun _ => Iff.rfl) (fun i : I => (T.beta B i * T.gamma C i) • T.U i)).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ G)
        intro i hi hnot
        have hz : T.gamma C i = 0 := by simpa [G,activeSlice] using hnot
        simp [hz]
  have hs := sylvester_dim f g
  rw [hg,show f.range = (betaRestrict T G).range from rfl,hf,hn,mulLeftLin_finrank,
    Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hs
  exact by simpa only [add_comm] using hs

#print axioms row_mass_to_V
#print axioms mulLeftLin_finrank
#print axioms sylvester_dim
#print axioms betaRestrict_finrank
#print axioms native_slice_sylvester
end M3Native
