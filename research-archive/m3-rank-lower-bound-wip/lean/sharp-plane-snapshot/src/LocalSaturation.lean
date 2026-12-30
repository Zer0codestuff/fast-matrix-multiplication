import LocalNative

/-! Output saturation for an exact nine-term native three-test section:
any outside output component allows projection killing a term. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native
variable {K P Q S I:Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem exists_projection_kill_outside {X:Type*} [AddCommGroup X] [Module K X]
    (L:Submodule K X) (v:X) (hv:v∉L) :
    ∃ f:X→ₗ[K] X, (∀ x∈L,f x=x) ∧ f v=0 := by
  obtain ⟨g,hg,hL⟩ := Submodule.exists_le_ker_of_notMem hv
  let f : X→ₗ[K] X := LinearMap.id-((LinearMap.toSpanSingleton K X v).comp ((g v)⁻¹ • g))
  refine ⟨f,?_,?_⟩
  · intro x hx
    have hh := LinearMap.mem_ker.mp (hL hx)
    simp [f,hh]
  · simp [f,hg]

theorem local_output_saturation [DecidableEq I]
    {T:MatrixTape K P Q S I}
    (E:Submodule K (Matrix P S K)) (h:localAC T E)
    (G:Finset I) (hG:supported T G E)
    (hLower:∀ (T':MatrixTape K P Q S I) (G':Finset I),
      localAC T' E → supported T' G' E → G.card≤G'.card)
    (L:Submodule K (Matrix Q S K))
    (hL:∀ C∈E,∀ A:Matrix Q P K,A*C∈L) :
    ∀ i∈G,T.V i∈L := by
  classical
  intro i hi
  by_contra hvi
  obtain ⟨f,hf,hfi⟩ := exists_projection_kill_outside L (T.V i) hvi
  let T' : MatrixTape K P Q S I :=
    ⟨T.U,fun j=>f (T.V j),fun j=>if j=i then 0 else T.W j⟩
  have hlocal : localAC T' E := by
    intro C hC A
    have hh := congrArg f (h C hC A)
    rw [hf _ (hL C hC A),map_sum] at hh
    simp_rw [map_smul] at hh
    rw [←hh]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hji:j=i
    · subst j
      simp [T',hfi]
    · have hgg : T'.gamma C j=T.gamma C j := by simp [MatrixTape.gamma,T',hji]
      rw [hgg]
      rfl
  have hsupp : supported T' (G.erase i) E := by
    intro C hC j hj
    by_cases hji:j=i
    · subst j
      simp [MatrixTape.gamma,T']
    · have hjG : j∉G := fun he=>hj (Finset.mem_erase.mpr ⟨hji,he⟩)
      have hgg : T'.gamma C j=T.gamma C j := by simp [MatrixTape.gamma,T',hji]
      rw [hgg]
      exact hG C hC j hjG
  have hcap:=hLower T' (G.erase i) hlocal hsupp
  rw [Finset.card_erase_of_mem hi] at hcap
  have he := Finset.card_pos.mpr ⟨i,hi⟩
  omega

theorem local_three_output_saturation [DecidableEq I]
    {T:MatrixTape K P Q S I}
    (E:Submodule K (Matrix P S K)) (h:localAC T E)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hE:Module.finrank K E=3)
    (G:Finset I) (hG:supported T G E) (h9:G.card=9)
    (L:Submodule K (Matrix Q S K))
    (hL:∀ C∈E,∀ A:Matrix Q P K,A*C∈L) :
    ∀ i∈G,T.V i∈L := by
  apply local_output_saturation E h G hG _ L hL
  intro T' G' hlocal hsupp
  rw [h9]
  exact local_native_three T' E hlocal hp hq hs hE G' hsupp

theorem local_native_col_mass (T:MatrixTape K P Q S I)
    (E:Submodule K (Matrix P S K)) (h:localAC T E)
    (G:Finset I) (hG:supported T G E) :
    Fintype.card Q*Module.finrank K (colAggregate E)≤G.card := by
  have hh := native_col_mass (completeLocal_exact T) (G.map Function.Embedding.inl)
    E (completeLocal_support T E h G hG)
  simpa using hh

theorem local_col_output_saturation [DecidableEq I]
    {T:MatrixTape K P Q S I}
    (E:Submodule K (Matrix P S K)) (h:localAC T E)
    (G:Finset I) (hG:supported T G E)
    (hcard:G.card=Fintype.card Q*Module.finrank K (colAggregate E))
    (L:Submodule K (Matrix Q S K))
    (hL:∀ C∈E,∀ A:Matrix Q P K,A*C∈L) :
    ∀ i∈G,T.V i∈L := by
  apply local_output_saturation E h G hG _ L hL
  intro T' G' hlocal hsupp
  rw [hcard]
  exact local_native_col_mass T' E hlocal G' hsupp


theorem native_three_rowPlane [IsAlgClosed K] [DecidableEq I]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (E:Submodule K (Matrix P S K))
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hE:Module.finrank K E=3)
    (G:Finset I) (hG:supported T G E) (h9:G.card=9) :
    ∀ i∈G, T.V i∈rowOnlyBank (rowAggregate E) := by
  apply local_three_output_saturation E (fun C _ A=>hT.mul_cycleAC A C)
    hp hq hs hE G hG h9
  intro C hC A q
  have hC' := test_le_rowOnlyBank E hC
  have he : (fun s=>(A*C) q s) = ∑ p,A q p • (fun s=>C p s) := by
    funext s
    simp [Matrix.mul_apply,Pi.smul_apply,smul_eq_mul]
  change (fun s=>(A*C) q s)∈rowAggregate E
  rw [he]
  exact Submodule.sum_mem _ (fun p _=>(rowAggregate E).smul_mem _ (hC' p))

/-- By weak plane-nine capacity in the transposed cyclic tape, the
literal V rowplane is exact (no exterior label is also in it). -/
theorem exterior_not_rowPlane [IsAlgClosed K] [Nonempty Q] [Nonempty S] [DecidableEq I]
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (E:Submodule K (Matrix P S K))
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) (hE:Module.finrank K E=3)
    (hR:Module.finrank K (rowAggregate E)=2)
    (G:Finset I) (hG:supported T G E) (h9:G.card=9) :
    ∀ i:Outside G,T.V i.val∉rowOnlyBank (rowAggregate E) := by
  intro i hi
  have hiG := (Finset.mem_sdiff.mp i.property).2
  have hI := native_three_rowPlane hT E hp hq hs hE G hG h9
  have hplane : planeGroup T.reverse.rotate (rowAggregate E) (insert i.val G) := by
    intro j hj q
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi q
    · exact hI j hj q
  have hc := weak_plane9 hT.reverse.rotate hs hq hp hr (rowAggregate E) hR _ hplane
  rw [Finset.card_insert_of_notMem hiG,h9] at hc
  omega

#print axioms exists_projection_kill_outside
#print axioms local_output_saturation
#print axioms local_native_col_mass
#print axioms local_col_output_saturation
#print axioms local_three_output_saturation
#print axioms native_three_rowPlane
#print axioms exterior_not_rowPlane
end M3SharpPlane
