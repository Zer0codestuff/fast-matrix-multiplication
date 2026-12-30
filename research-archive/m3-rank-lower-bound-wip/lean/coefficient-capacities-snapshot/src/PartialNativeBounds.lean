import PartialNativeThree
import NativeFour
import DoubleBankTape
/-! Restricted third-test lower bounds and exact quotient pivot deletion. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem native_mul_mem_activeU_partial {T : MatrixTape K P Q S I} (G : Finset I) (E : Submodule K (Matrix P S K)) (h : nativeThirdExact T E)
    (hE : supported T G E) (C : Matrix P S K) (hC : C ∈ E) (B : Matrix S Q K) :
    C*B ∈ activeU T G := by
  classical
  rw [← h C hC B]
  apply Submodule.sum_mem
  intro i hi
  by_cases hG : i ∈ G
  · exact Submodule.smul_mem _ _ (activeU_mem T G i hG)
  · simp [hE C hC i hG]

theorem outer_mem_activeU_partial {T : MatrixTape K P Q S I} (G : Finset I) (E : Submodule K (Matrix P S K)) (h : nativeThirdExact T E)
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
    exact native_mul_mem_activeU_partial G E h hE C hC B
  exact (Submodule.span_le.mpr hs) hv

theorem columnBank_le_activeU_partial {T : MatrixTape K P Q S I} (G : Finset I) (E : Submodule K (Matrix P S K)) (h : nativeThirdExact T E)
    (hE : supported T G E) : columnBank (Q := Q) (colAggregate E) ≤ activeU T G := by
  classical
  intro M hM
  have hsum : (∑ q : Q, outerRightLin (Pi.single q (1 : K)) (fun p => M p q)) = M := by
    ext p j
    simp only [Matrix.sum_apply]
    change (∑ q, M p q * (Pi.single q (1 : K) : Q → K) j) = M p j
    simp [Pi.single_apply,mul_ite]
  rw [← hsum]
  exact Submodule.sum_mem _ (fun q _ => outer_mem_activeU_partial G E h hE _ (hM q) _)

theorem native_col_mass_partial {T : MatrixTape K P Q S I} (G : Finset I) (E : Submodule K (Matrix P S K)) (h : nativeThirdExact T E)
    (hE : supported T G E) :
    Fintype.card Q * Module.finrank K (colAggregate E) ≤ G.card := by
  have hl := Submodule.finrank_mono (columnBank_le_activeU_partial G E h hE)
  rw [columnBank_finrank] at hl
  exact le_trans hl (activeU_finrank_le T G)

/-- Kernel test for the untouched second coefficient bank. -/
theorem betaRestrict_ker_row_annihilator
    {T : MatrixTape K P Q S I} (G : Finset I) (E : Submodule K (Matrix P S K))
    (h : nativeThirdExact T E) (hE : supported T G E) :
    (betaRestrict T G).ker≤columnBank (Q:=Q) (laneAnnihilator (rowAggregate E)) := by
  classical
  intro B hB q
  have hzero (C : Matrix P S K) (hC : C∈E) : C*B=0 := by
    rw [← native_mul_sum_support_partial C (h C hC) B G (fun i hi=>hE C hC i hi)]
    apply Finset.sum_eq_zero
    intro i hi
    have hz : T.beta B i=0 := congrFun (LinearMap.mem_ker.mp hB) ⟨i,hi⟩
    simp [hz]
  apply (Submodule.mem_dualAnnihilator (dotLin (fun s=>B s q))).mpr
  intro r hr
  apply LinearMap.mem_ker.mp
  apply (Submodule.span_le.mpr ?_) hr
  rintro _ ⟨C,⟨C',hC',rfl⟩,p,rfl⟩
  apply LinearMap.mem_ker.mpr
  change dotProduct (fun s=>B s q) (fun s=>C' p s)=0
  rw [dotProduct_comm]
  exact congrFun (congrFun (hzero C' hC') p) q

theorem native_row_mass_partial
    {T : MatrixTape K P Q S I} (G : Finset I) (E : Submodule K (Matrix P S K))
    (h : nativeThirdExact T E) (hE : supported T G E) :
    Fintype.card Q*Module.finrank K (rowAggregate E)≤G.card := by
  have hh := Submodule.finrank_mono (betaRestrict_ker_row_annihilator G E h hE)
  rw [columnBank_finrank] at hh
  have hd := laneAnnihilator_finrank (rowAggregate E)
  have hD := LinearMap.finrank_range_add_finrank_ker (betaRestrict T G)
  rw [Module.finrank_matrix,Module.finrank_self,mul_one] at hD
  have hR := Submodule.finrank_le (betaRestrict T G).range
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hR
  have hm := congrArg (fun n:ℕ=>Fintype.card Q*n) hd
  rw [Nat.mul_add,mul_comm (Fintype.card Q) (Fintype.card S)] at hm
  omega

theorem native_three_partial {T : MatrixTape K P Q S I}
    (hp : Fintype.card P=3) (hs : Fintype.card S=3)
    (G : Finset I) (E : Submodule K (Matrix P S K))
    (h : nativeThirdExact T E) (hE : supported T G E)
    (h3 : Module.finrank K E=3) : 3*Fintype.card Q≤G.card := by
  by_cases hc : 3≤Module.finrank K (colAggregate E)
  · have h1 := Nat.mul_le_mul_left (Fintype.card Q) hc
    rw [mul_comm (Fintype.card Q) 3] at h1
    exact h1.trans (native_col_mass_partial G E h hE)
  by_cases hr : 3≤Module.finrank K (rowAggregate E)
  · have h1 := Nat.mul_le_mul_left (Fintype.card Q) hr
    rw [mul_comm (Fintype.card Q) 3] at h1
    exact h1.trans (native_row_mass_partial G E h hE)
  obtain ⟨H,hH1,hH2⟩ := extend_to_two (colAggregate E) (by omega)
    (by rw [Module.finrank_fintype_fun_eq_card,hp]; omega)
  obtain ⟨R,hR1,hR2⟩ := extend_to_two (rowAggregate E) (by omega)
    (by rw [Module.finrank_fintype_fun_eq_card,hs]; omega)
  exact native_three_in_doubleBank_partial G E h hE h3 H R hH2 hR2
    (le_trans (test_le_doubleBank E) (doubleBank_mono hH1 hR1))

/-- A native third restriction is preserved by killing independent projected
first coefficient pivots with a linear graph projection. -/
theorem native_graph_delete_U [DecidableEq I]
    {T : MatrixTape K P Q S I} (G : Finset I) (E : Submodule K (Matrix P S K))
    (h : nativeThirdExact T E) (hE : supported T G E)
    (H : Submodule K (Matrix P Q K)) (hH : ∀ C∈E,∀ B : Matrix S Q K,C*B∈H)
    (J : Finset I) (hJ : J⊆G)
    (hli : LinearIndependent K (fun i : ↥J=>H.mkQ (T.U i))) :
    ∃ T' : MatrixTape K P Q S I,
      nativeThirdExact T' E ∧ supported T' (G\J) E ∧ T'.V=T.V := by
  classical
  obtain ⟨L,hL⟩ := linear_interpolate hli (fun i : ↥J=>T.U i)
  let F : Matrix P Q K →ₗ[K] Matrix P Q K := LinearMap.id-L.comp H.mkQ
  have hF (i : I) (hi : i∈J) : F (T.U i)=0 := by
    change T.U i-L (H.mkQ (T.U i))=0
    rw [hL ⟨i,hi⟩,sub_self]
  let T' : MatrixTape K P Q S I :=
    ⟨fun i=>F (T.U i),T.V,fun i=>if i∈J then 0 else T.W i⟩
  have hg (C : Matrix P S K) (i : I) (hi : i∉J) : T'.gamma C i=T.gamma C i := by
    simp [MatrixTape.gamma,T',hi]
  have hz (C : Matrix P S K) (i : I) (hi : i∈J) : T'.gamma C i=0 := by
    simp [MatrixTape.gamma,T',hi]
  refine ⟨T',?_,?_,rfl⟩
  · intro C hC B
    have he := congrArg F (h C hC B)
    rw [map_sum] at he
    simp_rw [map_smul] at he
    have hf : F (C*B)=C*B := by
      change C*B-L (H.mkQ (C*B))=C*B
      have hz : H.mkQ (C*B)=0 := (Submodule.Quotient.mk_eq_zero H).mpr (hH C hC B)
      rw [hz,map_zero,sub_zero]
    rw [hf] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro i hi
    change (T.beta B i*T'.gamma C i) • F (T.U i)=_
    by_cases hj : i∈J
    · rw [hF i hj,smul_zero,smul_zero]
    · rw [hg C i hj]
  · intro C hC i hi
    by_cases hj : i∈J
    · exact hz C i hj
    · rw [hg C i hj]
      exact hE C hC i (fun hG=>hi (Finset.mem_sdiff.mpr ⟨hG,hj⟩))

theorem native_mul_in_colBank (E : Submodule K (Matrix P S K))
    (C : Matrix P S K) (hC : C∈E) (B : Matrix S Q K) :
    C*B∈columnBank (Q:=Q) (colAggregate E) := by
  intro q
  have he : (fun p=>(C*B) p q)=∑ s,B s q • (fun p=>C p s) := by
    funext p
    simp [Matrix.mul_apply,Finset.sum_apply,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ (fun s _=>Submodule.smul_mem _ _
    (Submodule.subset_span ⟨C,hC,s,rfl⟩))

theorem projected_U_rank_budget
    (T : MatrixTape K P Q S I) (G : Finset I) (H : Submodule K (Matrix P Q K)) :
    ∃ J⊆G, LinearIndependent K (fun i : ↥J=>H.mkQ (T.U i)) ∧
      Module.finrank K (activeU T G)≤Module.finrank K H+J.card := by
  obtain ⟨J,hJ,hli,hcard⟩ := finset_span_basis (K:=K) G (fun i=>H.mkQ (T.U i))
  refine ⟨J,hJ,hli,?_⟩
  let L := H.mkQ.domRestrict (activeU T G)
  have hr : L.range=(activeU T G).map H.mkQ := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v.val,v.property,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,rfl⟩
  have hmap : Module.finrank K L.range=J.card := by
    rw [hr]
    rw [activeU,Submodule.map_span]
    rw [← Set.range_comp]
    exact hcard.symm
  have hk : Module.finrank K L.ker≤Module.finrank K H := by
    let F : L.ker→ₗ[K] H := {
      toFun := fun v=>⟨v.val.val,(Submodule.Quotient.mk_eq_zero H).mp (LinearMap.mem_ker.mp v.property)⟩
      map_add' := by intro a b; rfl
      map_smul' := by intro a b; rfl }
    have hi : Function.Injective F := by
      intro a b he
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : H=>x.val) he
    exact LinearMap.finrank_le_finrank_of_injective hi
  have hd := LinearMap.finrank_range_add_finrank_ker L
  rw [hmap] at hd
  omega

theorem native_three_projected_U_budget
    {T : MatrixTape K P Q S I} (hp : Fintype.card P=3) (hs : Fintype.card S=3)
    (G : Finset I) (E : Submodule K (Matrix P S K))
    (h : nativeThirdExact T E) (hE : supported T G E) (h3 : Module.finrank K E=3) :
    3*Fintype.card Q+Module.finrank K (activeU T G)≤
      G.card+Fintype.card Q*Module.finrank K (colAggregate E) := by
  classical
  let H := columnBank (Q:=Q) (colAggregate E)
  obtain ⟨J,hJ,hli,hd⟩ := projected_U_rank_budget T G H
  obtain ⟨T',hT',hE',_⟩ := native_graph_delete_U G E h hE H
    (native_mul_in_colBank E) J hJ hli
  have hN := native_three_partial hp hs (G\J) E hT' hE' h3
  rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hJ] at hN
  change Module.finrank K (activeU T G)≤Module.finrank K H+J.card at hd
  rw [columnBank_finrank] at hd
  have hj := Finset.card_le_card hJ
  omega

#print axioms native_three_partial
#print axioms native_graph_delete_U
#print axioms native_three_projected_U_budget
end M3Native
