import PivotFamily
import GlobalRowCap
/-! Exact stationary pair lifting, including the missing pivot masks.
The original coefficient values are used; only support, not values,
is transported through a reciprocal normalization of the rectangle. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S] [DecidableEq I]

theorem projected_beta_relation {T : MatrixTape K (Option P) Q S I}
    (h : T.BrentExact) (B : Matrix S Q K) (p : P) (q : Q) (s : S) :
    ∑ i,T.beta B i*barU T i p q*dColumn T i s=0 := by
  classical
  have hh := h.beta_slice B s none (some p) q
  rw [if_neg (show (none : Option P)≠some p by simp)] at hh
  rw [← hh]
  apply Finset.sum_congr rfl
  intro i hi
  change T.beta B i*T.U i (some p) q*T.W i s none=_
  ring

theorem stationary_pair_lift
    {T : MatrixTape K (Option P) Q S I} (h : T.IsMinimal)
    (hp : Fintype.card P=2) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hr : Fintype.card I=21) (h4 : (pointLabels T).card=4)
    (J : Pivot T) (B : Matrix S Q K) (b : Q→K) (hb : b≠0)
    (i j : I) (hi : i∈pivotRetained T J) (hj : j∈pivotRetained T J) (hij : i≠j)
    (hbi : T.beta B i≠0) (hbj : T.beta B j≠0)
    (hrest : ∀ k∈pivotRetained T J,k≠i→k≠j→T.beta B k=0)
    (hrow : rowPoint T b {i,j}) :
    dColumn T i=0 ∧ dColumn T j=0 := by
  classical
  have houtside (k : I) (hk : k∈pivotRetained T J) : k∉pointLabels T :=
    fun he => (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_left _ he)
  have hnotPivot (k : I) (hk : k∈pivotRetained T J) : k∉J.val :=
    fun he => (Finset.mem_sdiff.mp hk).2 (Finset.mem_union_right _ he)
  let cross (k : I) (p : P) (q q' : Q) : K :=
    barU T k p q*b q'-barU T k p q'*b q
  have hcrossRow (k : I) (hk : k∈({i,j} : Finset I)) (p : P) (q q' : Q) : cross k p q q'=0 := by
    obtain ⟨c,hc⟩ := hrow k hk p
    simp only [cross,hc]
    ring
  have hsum (p : P) (q q' : Q) :
      ∑ k∈J.val,(T.beta B k*cross k p q q') • dColumn T k=0 := by
    funext s
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    have hall : ∑ k,T.beta B k*cross k p q q'*dColumn T k s=0 := by
      simp only [cross,mul_sub,sub_mul,Finset.sum_sub_distrib]
      have h1 := congrArg (fun x : K => x*b q') (projected_beta_relation h.1 B p q s)
      have h2 := congrArg (fun x : K => x*b q) (projected_beta_relation h.1 B p q' s)
      rw [Finset.sum_mul] at h1 h2
      have he₁ : ∑ k : I,T.beta B k*(barU T k p q*b q')*dColumn T k s=0 := by
        convert h1 using 1
        · apply Finset.sum_congr rfl; intro k hk; ring
        · ring
      have he₂ : ∑ k : I,T.beta B k*(barU T k p q'*b q)*dColumn T k s=0 := by
        convert h2 using 1
        · apply Finset.sum_congr rfl; intro k hk; ring
        · ring
      rw [he₁,he₂,sub_self]
    rw [← hall]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k hk hkJ
    by_cases hk0 : k∈pointLabels T
    · simp [cross,pointLabels_zero T k hk0]
    · have hkR : k∈pivotRetained T J := Finset.mem_sdiff.mpr ⟨hk,by simp [hk0,hkJ]⟩
      by_cases hkpair : k∈({i,j} : Finset I)
      · simp [hcrossRow k hkpair p q q']
      · have hki : k≠i := fun e => hkpair (by simp [e])
        have hkj : k≠j := fun e => hkpair (by simp [e])
        simp [hrest k hkR hki hkj]
  have hpivotCross (k : I) (hk : k∈J.val) (p : P) (q q' : Q) :
      T.beta B k*cross k p q q'=0 := by
    classical
    obtain ⟨f,hf⟩ := linear_interpolate (Y := K) J.property.2.2
      (fun l : {l // l∈J.val} => if l.val=k then (1 : K) else 0)
    have hh := congrArg f (hsum p q q')
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hh
    have he : ∑ l∈J.val,T.beta B l*cross l p q q'*f (dColumn T l)=
        T.beta B k*cross k p q q' := by
      rw [Finset.sum_eq_single k]
      · have he := hf ⟨k,hk⟩
        simp at he
        rw [he,mul_one]
      · intro l hl hlk
        have he := hf ⟨l,hl⟩
        simp [hlk] at he
        simp [he]
      · exact fun hkn => (hkn hk).elim
    rw [he] at hh
    exact hh
  have hpivotBeta (k : I) (hk : k∈J.val) : T.beta B k=0 := by
    by_contra hbn
    have hkr (p : P) : ∃ c : K,∀ q,barU T k p q=c*b q := by
      apply proportional_of_cross hb
      intro q q'
      have hh := (mul_eq_zero.mp (hpivotCross k hk p q q')).resolve_left hbn
      change barU T k p q*b q'-barU T k p q'*b q=0 at hh
      linear_combination -(sub_eq_zero.mp hh)
    have hki : k≠i := fun e => hnotPivot i hi (e ▸ hk)
    have hkj : k≠j := fun e => hnotPivot j hj (e ▸ hk)
    let R : Finset I := {i,j,k}
    have hR (l : I) (hl : l∈R) : l∉pointLabels T := by
      simp only [R,Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with he|he|he
      · subst l; exact houtside i hi
      · subst l; exact houtside j hj
      · subst l; exact fun he => Finset.disjoint_left.mp J.property.2.1 he hk
    have hrowR : rowPoint T b R := by
      intro l hl p
      simp only [R,Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with he|he|he
      · subst l; exact hrow i (by simp) p
      · subst l; exact hrow j (by simp) p
      · subst l; exact hkr p
    have hh := offender_row_cap h hp hq hs hr h4 R hR b hb hrowR
    simp [R,hij,Ne.symm hij,hki,Ne.symm hki,hkj,Ne.symm hkj] at hh
  have htwo (p : P) (q : Q) (s : S) :
      T.beta B i*barU T i p q*dColumn T i s+
      T.beta B j*barU T j p q*dColumn T j s=0 := by
    have he : ∑ k∈({i,j} : Finset I),T.beta B k*barU T k p q*dColumn T k s=0 := by
      rw [← projected_beta_relation h.1 B p q s]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k hk hnot
      by_cases hk0 : k∈pointLabels T
      · simp [pointLabels_zero T k hk0]
      · by_cases hkJ : k∈J.val
        · simp [hpivotBeta k hkJ]
        · have hkR : k∈pivotRetained T J := Finset.mem_sdiff.mpr ⟨hk,by simp [hk0,hkJ]⟩
          simp [hrest k hkR (fun e => hnot (by simp [e])) (fun e => hnot (by simp [e]))]
    rw [Finset.sum_insert (fun h => hij (Finset.mem_singleton.mp h)),Finset.sum_singleton] at he
    exact he
  have hlen : Fintype.card ↥(pivotRetained T J)=15 := by rw [Fintype.card_coe,pivotRetained_card T J hr h4]
  have hnonprop (c : K) : barU T j≠c • barU T i := by
    intro he
    exact rect_W_no_proportional (pivotTape_exact h.1 J).rotate hq hs hp (by omega)
      ⟨i,hi⟩ ⟨j,hj⟩ (fun e => hij (congrArg Subtype.val e)) c he
  have hei : (fun p : P×Q => T.beta B i*barU T i p.1 p.2)≠0 := by
    intro he
    apply outside_point_nonzero T i (houtside i hi)
    ext p q
    exact (mul_eq_zero.mp (congrFun he (p,q))).resolve_left hbi
  have hej : dColumn T j=0 := by
    by_contra hn
    obtain ⟨⟨c,hc⟩,_⟩ := two_simple_relation
      (fun p : P×Q => T.beta B i*barU T i p.1 p.2)
      (fun p : P×Q => T.beta B j*barU T j p.1 p.2)
      (dColumn T i) (dColumn T j) hei hn (fun p s => htwo p.1 p.2 s)
    apply hnonprop (c*T.beta B i/T.beta B j)
    ext p q
    change barU T j p q=(c*T.beta B i/T.beta B j)*barU T i p q
    have hh := hc (p,q)
    field_simp [hbj]
    linear_combination hh
  obtain ⟨p,hp0⟩ := exists_nonzero_coord hei
  refine ⟨?_,hej⟩
  funext s
  have hh := htwo p.1 p.2 s
  rw [hej] at hh
  simp only [Pi.zero_apply,mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left hp0

#print axioms projected_beta_relation
#print axioms stationary_pair_lift
end M3Native
