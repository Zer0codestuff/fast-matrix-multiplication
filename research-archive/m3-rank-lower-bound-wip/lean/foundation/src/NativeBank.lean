import AllFieldRectangular
/-! Native-bank dimension under arbitrary physical test spaces. -/
open scoped BigOperators
namespace M3Native
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
open M3Foundation

/-- Column aggregate of a physical test space. -/
def colAggregate (E : Submodule K (Matrix P S K)) :
    Submodule K (P → K) :=
  Submodule.span K {v | ∃ C ∈ E, ∃ s : S, v = fun p => C p s}

def columnBank (H : Submodule K (P → K)) : Submodule K (Matrix P Q K) where
  carrier := {M | ∀ q, (fun p => M p q) ∈ H}
  zero_mem' := by intro q; exact H.zero_mem
  add_mem' := by
    intro M N hM hN q
    exact H.add_mem (hM q) (hN q)
  smul_mem' := by
    intro a M hM q
    exact H.smul_mem a (hM q)

def columnBankEquiv (H : Submodule K (P → K)) :
    columnBank (Q := Q) H ≃ₗ[K] (Q → H) where
  toFun M q := ⟨fun p => M.val p q,M.property q⟩
  invFun v := ⟨fun p q => (v q).val p, fun q => (v q).property⟩
  left_inv M := by apply Subtype.ext; rfl
  right_inv v := by funext q; apply Subtype.ext; rfl
  map_add' M N := by funext q; apply Subtype.ext; rfl
  map_smul' a M := by funext q; apply Subtype.ext; rfl

theorem columnBank_finrank (H : Submodule K (P → K)) :
    Module.finrank K (columnBank (Q := Q) H) =
      Fintype.card Q * Module.finrank K H := by
  rw [(columnBankEquiv (Q := Q) H).finrank_eq,Module.finrank_pi_fintype]
  simp

/-- The subspace of the ambient U-bank retained at labels in G. -/
def activeU (T : MatrixTape K P Q S I) (G : Finset I) :
    Submodule K (Matrix P Q K) :=
  Submodule.span K (Set.range fun i : {i // i ∈ G} => T.U i)

def supported (T : MatrixTape K P Q S I) (G : Finset I)
    (E : Submodule K (Matrix P S K)) : Prop :=
  ∀ C ∈ E, ∀ i ∉ G, T.gamma C i = 0

theorem activeU_mem (T : MatrixTape K P Q S I) (G : Finset I)
    (i : I) (hi : i ∈ G) : T.U i ∈ activeU T G :=
  Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

theorem native_mul_mem_activeU {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (E : Submodule K (Matrix P S K))
    (hE : supported T G E) (C : Matrix P S K) (hC : C ∈ E) (B : Matrix S Q K) :
    C*B ∈ activeU T G := by
  classical
  rw [← h.mul_cycleCB C B]
  apply Submodule.sum_mem
  intro i hi
  by_cases hG : i ∈ G
  · exact Submodule.smul_mem _ _ (activeU_mem T G i hG)
  · simp [hE C hC i hG]

def outerRightLin (q : Q → K) : (P → K) →ₗ[K] Matrix P Q K where
  toFun v := fun p j => v p * q j
  map_add' a b := by ext p j; change (a p+b p)*q j=a p*q j+b p*q j; ring
  map_smul' a v := by ext p j; change (a*v p)*q j=a*(v p*q j); ring

theorem outer_mem_activeU {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (E : Submodule K (Matrix P S K))
    (hE : supported T G E) (v : P → K) (hv : v ∈ colAggregate E)
    (q : Q → K) : outerRightLin q v ∈ activeU T G := by
  classical
  have hs : ({v | ∃ C ∈ E, ∃ s : S, v = fun p => C p s} : Set (P → K)) ⊆
      (activeU T G).comap (outerRightLin q) := by
    intro v' hv'
    rcases hv' with ⟨C,hC,s,rfl⟩
    let B : Matrix S Q K := fun s' j => if s'=s then q j else 0
    have he : outerRightLin q (fun p => C p s) = C*B := by
      ext p j
      change C p s * q j = ∑ s', C p s' * (if s'=s then q j else 0)
      simp [mul_ite]
    change outerRightLin q (fun p => C p s) ∈ activeU T G
    rw [he]
    exact native_mul_mem_activeU h G E hE C hC B
  exact (Submodule.span_le.mpr hs) hv

theorem columnBank_le_activeU {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (E : Submodule K (Matrix P S K))
    (hE : supported T G E) : columnBank (Q := Q) (colAggregate E) ≤ activeU T G := by
  classical
  intro M hM
  have hsum : (∑ q : Q, outerRightLin (Pi.single q (1 : K)) (fun p => M p q)) = M := by
    ext p j
    simp only [Matrix.sum_apply]
    change (∑ q, M p q * (Pi.single q (1 : K) : Q → K) j) = M p j
    simp [Pi.single_apply,mul_ite]
  rw [← hsum]
  exact Submodule.sum_mem _ (fun q _ => outer_mem_activeU h G E hE _ (hM q) _)

theorem activeU_finrank_le (T : MatrixTape K P Q S I) (G : Finset I) :
    Module.finrank K (activeU T G) ≤ G.card := by
  have he := finrank_range_le_card (R := K) (fun i : {i // i ∈ G} => T.U i)
  rw [Fintype.card_coe] at he
  exact he

/-- General native mass inequality, determined solely by the physical
column aggregate and the number of active literal factors. -/
theorem native_col_mass {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (E : Submodule K (Matrix P S K))
    (hE : supported T G E) :
    Fintype.card Q * Module.finrank K (colAggregate E) ≤ G.card := by
  have hl := Submodule.finrank_mono (columnBank_le_activeU h G E hE)
  rw [columnBank_finrank] at hl
  exact le_trans hl (activeU_finrank_le T G)

#print axioms columnBank_finrank
#print axioms columnBank_le_activeU
#print axioms native_col_mass
end M3Native
