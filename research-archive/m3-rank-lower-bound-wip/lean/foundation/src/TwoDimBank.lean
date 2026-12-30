import DegenerateTriple
/-! Two-dimensional physical aggregate charts and their exact double-bank dimensions. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem pair_basis_of_nonzero (H : Submodule K (P → K)) (hH : Module.finrank K H=2)
    (b : P → K) (hb : b∈H) (hb0 : b≠0) :
    ∃ a∈H, LinearIndependent K (![a,b] : Fin 2 → P → K) ∧
      H=Submodule.span K ({a,b} : Set (P → K)) := by
  have hl : (K ∙ b) ≤ H := (Submodule.span_singleton_le_iff_mem _ _).mpr hb
  have hd : Module.finrank K (K ∙ b) = 1 := finrank_span_singleton hb0
  have hlt : K ∙ b < H := lt_of_le_of_ne hl (fun he => by rw [he,hH] at hd; omega)
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_lt hlt
  have hli : LinearIndependent K (![a,b] : Fin 2 → P → K) := by
    apply linearIndependent_fin2.mpr
    exact ⟨hb0,fun c hc => han (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)⟩
  refine ⟨a,ha,hli,?_⟩
  have hsup : (K ∙ b) ⊔ K ∙ a ≤ H := sup_le hl ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
  have hd' := Submodule.finrank_sup_span_singleton han
  have he := Submodule.eq_of_le_of_finrank_le hsup (by omega)
  rw [← he,← Submodule.span_union]
  congr 1
  ext v
  simp [or_comm]

theorem dual_pair (a b : P → K) (h : LinearIndependent K (![a,b] : Fin 2 → P → K)) :
    ∃ x y : P → K, dotProduct x a=1 ∧ dotProduct x b=0 ∧
      dotProduct y a=0 ∧ dotProduct y b=1 := by
  obtain ⟨f,hf⟩ := linear_interpolate (Y := K) h (![1,0] : Fin 2 → K)
  obtain ⟨g,hg⟩ := linear_interpolate (Y := K) h (![0,1] : Fin 2 → K)
  obtain ⟨x,hx⟩ := dotLin_surjective f
  obtain ⟨y,hy⟩ := dotLin_surjective g
  refine ⟨x,y,?_,?_,?_,?_⟩
  · exact (LinearMap.congr_fun hx a).trans (hf 0)
  · exact (LinearMap.congr_fun hx b).trans (hf 1)
  · exact (LinearMap.congr_fun hy a).trans (hg 0)
  · exact (LinearMap.congr_fun hy b).trans (hg 1)

theorem span_pair_coords (a b x y v : P → K)
    (hx1 : dotProduct x a=1) (hx2 : dotProduct x b=0)
    (hy1 : dotProduct y a=0) (hy2 : dotProduct y b=1)
    (hv : v ∈ Submodule.span K ({a,b} : Set (P → K))) :
    v = dotProduct x v • a + dotProduct y v • b := by
  let f : (P → K) →ₗ[K] (P → K) :=
    (dotLin x).smulRight a + (dotLin y).smulRight b - LinearMap.id
  have hl : Submodule.span K ({a,b} : Set (P → K)) ≤ f.ker := by
    apply Submodule.span_le.mpr
    intro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with hu | hu
    · subst u
      apply LinearMap.mem_ker.mpr
      change dotProduct x a • a + dotProduct y a • b - a = 0
      simp [hx1,hy1]
    · subst u
      apply LinearMap.mem_ker.mpr
      change dotProduct x b • a + dotProduct y b • b - b = 0
      simp [hx2,hy2]
  have hh := LinearMap.mem_ker.mp (hl hv)
  change dotProduct x v • a + dotProduct y v • b - v = 0 at hh
  exact (sub_eq_zero.mp hh).symm

def doubleBank (H : Submodule K (P → K)) (R : Submodule K (S → K)) :
    Submodule K (Matrix P S K) :=
  columnBank (Q := S) H ⊓ (columnBank (Q := P) R).comap
    (Matrix.transposeLinearEquiv P S K K).toLinearMap

theorem test_le_doubleBank (E : Submodule K (Matrix P S K)) :
    E ≤ doubleBank (colAggregate E) (rowAggregate E) := by
  intro C hC
  refine ⟨?_,?_⟩
  · intro s
    exact Submodule.subset_span ⟨C,hC,s,rfl⟩
  · intro p
    exact Submodule.subset_span ⟨C.transpose,Submodule.mem_map.mpr ⟨C,hC,rfl⟩,p,rfl⟩

theorem rowApply_mem_rowBank (H : Submodule K (P → K)) (R : Submodule K (S → K))
    (M : Matrix P S K) (hM : M∈doubleBank H R) (x : P → K) :
    rowApply x M ∈ R := by
  have hsum : rowApply x M = ∑ p,x p • M p := by
    funext s
    simp [rowApply,Matrix.vecMul,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hsum]
  exact Submodule.sum_mem _ (fun p hp => R.smul_mem _ (hM.2 p))

theorem doubleBank_decomp (H : Submodule K (P → K)) (R : Submodule K (S → K))
    (a b x y : P → K)
    (hH : H=Submodule.span K ({a,b} : Set (P → K)))
    (hx1 : dotProduct x a=1) (hx2 : dotProduct x b=0)
    (hy1 : dotProduct y a=0) (hy2 : dotProduct y b=1)
    (M : Matrix P S K) (hM : M∈doubleBank H R) :
    M = Matrix.vecMulVec a (rowApply x M) + Matrix.vecMulVec b (rowApply y M) := by
  ext p s
  have hh := span_pair_coords a b x y (fun p => M p s) hx1 hx2 hy1 hy2 (hH ▸ hM.1 s)
  have he := congrFun hh p
  change M p s = (dotProduct x (fun p => M p s))*a p + (dotProduct y (fun p => M p s))*b p at he
  change M p s = a p*(dotProduct x (fun p => M p s))+b p*(dotProduct y (fun p => M p s))
  simpa only [mul_comm (a p),mul_comm (b p)] using he

theorem outer_mem_doubleBank {H : Submodule K (P → K)} {R : Submodule K (S → K)}
    {a : P → K} {s : S → K} (ha : a∈H) (hs : s∈R) :
    Matrix.vecMulVec a s ∈ doubleBank H R := by
  refine ⟨?_,?_⟩
  · intro j
    have hh := H.smul_mem (s j) ha
    convert hh using 1
    funext p
    change a p*s j=s j*a p
    ring
  · intro i
    exact R.smul_mem (a i) hs

theorem doubleBank_finrank_two_left (H : Submodule K (P → K)) (R : Submodule K (S → K))
    (hH : Module.finrank K H=2) :
    Module.finrank K (doubleBank H R)=2*Module.finrank K R := by
  have hn : H≠⊥ := by
    intro he
    rw [he,finrank_bot] at hH
    omega
  obtain ⟨b,hb,hb0⟩ := (Submodule.ne_bot_iff _).mp hn
  obtain ⟨a,ha,hli,hspan⟩ := pair_basis_of_nonzero H hH b hb hb0
  obtain ⟨x,y,hx1,hx2,hy1,hy2⟩ := dual_pair a b hli
  let f := (pairEmbed (Q := S) a b).comp (R.subtype.prodMap R.subtype)
  have hi : Function.Injective f := by
    intro r s he
    have hh := pairEmbed_injective a b x y hx1 hx2 hy1 hy2 he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))
  have he : f.range=doubleBank H R := by
    ext M
    constructor
    · rintro ⟨r,rfl⟩
      exact Submodule.add_mem _ (outer_mem_doubleBank ha r.1.property)
        (outer_mem_doubleBank hb r.2.property)
    · intro hM
      refine ⟨(⟨rowApply x M,rowApply_mem_rowBank H R M hM x⟩,
        ⟨rowApply y M,rowApply_mem_rowBank H R M hM y⟩),?_⟩
      exact (doubleBank_decomp H R a b x y hspan hx1 hx2 hy1 hy2 M hM).symm
  have hd := (LinearEquiv.ofInjective _ hi).finrank_eq
  rw [Module.finrank_prod,he] at hd
  omega

#print axioms pair_basis_of_nonzero
#print axioms dual_pair
#print axioms doubleBank_finrank_two_left
end M3Native
