import LocalLine
/-! Lift the point-capacity two from exact pivot rectangles to a fixed
physical row of the projected first bank on all seventeen labels. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S]

def rowPoint (T : MatrixTape K (Option P) Q S I) (b : Q→K) (R : Finset I) : Prop :=
  ∀ i∈R,∀ p,∃ c : K,∀ q,barU T i p q=c*b q

theorem offender_pivot_partner {T : MatrixTape K (Option P) Q S I}
    (hD : Module.finrank K (outsideLane T (pointLabels T))=2)
    (i : I) (hi : i∉pointLabels T) (hi0 : dColumn T i≠0) :
    ∃ j : I,j∉pointLabels T ∧ dColumn T j∉K ∙ dColumn T i := by
  classical
  by_contra hn
  push Not at hn
  have he : outsideLane T (pointLabels T)≤K ∙ dColumn T i := by
    apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    exact hn j (Finset.mem_sdiff.mp j.property).2
  have hd := Submodule.finrank_mono he
  rw [hD,finrank_span_singleton hi0] at hd
  omega

theorem offender_two_pivots_exist {T : MatrixTape K (Option P) Q S I}
    (hD : Module.finrank K (outsideLane T (pointLabels T))=2) :
    ∃ i j : I, i∉pointLabels T ∧ j∉pointLabels T ∧
      dColumn T i≠0 ∧ dColumn T j∉K ∙ dColumn T i := by
  classical
  have hD0 : outsideLane T (pointLabels T)≠⊥ := by
    intro he; rw [he,finrank_bot] at hD; omega
  have hn : ∃ i : I,i∉pointLabels T ∧ dColumn T i≠0 := by
    by_contra hn
    push Not at hn
    apply hD0
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    exact hn i (Finset.mem_sdiff.mp i.property).2
  obtain ⟨i,hi,hi0⟩ := hn
  obtain ⟨j,hj,hj0⟩ := offender_pivot_partner hD i hi hi0
  exact ⟨i,j,hi,hj,hi0,hj0⟩

noncomputable def erasePair (R : Finset I) (i j : I) : Finset I := by
  classical
  exact R\{i,j}

theorem offender_pivot_retained_row_cap
    {T : MatrixTape K (Option P) Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=2) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hr : Fintype.card I=21) (h4 : (pointLabels T).card=4)
    (R : Finset I) (hR : ∀ i∈R,i∉pointLabels T) (b : Q→K) (hb : b≠0)
    (hrow : rowPoint T b R)
    (i j : I) (hi : i∉pointLabels T) (hj : j∉pointLabels T)
    (hi0 : dColumn T i≠0) (hj0 : dColumn T j∉K ∙ dColumn T i) :
    (erasePair R i j).card≤2 := by
  classical
  change (R\{i,j}).card≤2
  have hij : i≠j := fun he => hj0 (he ▸ Submodule.subset_span (by simp))
  let J : Finset I := {i,j}
  have hli : LinearIndependent K (fun k : {k // k∈J} => dColumn T k) := by
    change LinearIndepOn K (dColumn T) (↑J : Set I)
    rw [show (↑J : Set I)={i,j} by simp [J]]
    apply (linearIndepOn_pair_iff _ hij hi0).mpr
    intro c he
    exact hj0 (Submodule.mem_span_singleton.mpr ⟨c,he⟩)
  obtain ⟨T',hT',hU',_⟩ := h.exists_pivot_rectangle (pointLabels T) J
    (fun i hi p q => congrFun (congrFun (pointLabels_zero T i hi) p) q) hli
  have hdis : Disjoint (pointLabels T) J := by
    apply Finset.disjoint_left.mpr
    intro k hk hJ
    simp only [J,Finset.mem_insert,Finset.mem_singleton] at hJ
    rcases hJ with rfl|rfl
    · exact hi hk
    · exact hj hk
  let Ret := Finset.univ\(pointLabels T∪J)
  have hcard : Fintype.card ↥Ret=15 := by
    rw [Fintype.card_coe,show Ret=Finset.univ\(pointLabels T∪J) from rfl,
      Finset.card_sdiff,Finset.inter_univ,Finset.card_union_of_disjoint hdis,
      Finset.card_univ,hr,h4,show J.card=2 by simp [J,hij]]
  let R' := (Finset.univ : Finset ↥Ret).filter (fun k => k.val∈R)
  have he : R'.image Subtype.val=R\J := by
    ext k
    constructor
    · intro hk
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hl).2,
        fun hJ => (Finset.mem_sdiff.mp l.property).2 (Finset.mem_union_right _ hJ)⟩
    · intro hk
      have hRet : k∈Ret := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
        (Finset.mem_union.mp h).elim (hR k (Finset.mem_sdiff.mp hk).1) (Finset.mem_sdiff.mp hk).2⟩
      exact Finset.mem_image.mpr ⟨⟨k,hRet⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hk).1⟩,rfl⟩
  have hc : R'.card=(R\J).card := by
    rw [← he,Finset.card_image_of_injective _ Subtype.val_injective]
  have hpoint : colPoint T'.reverse.rotate.rotate b R' := by
    intro k hk p
    obtain ⟨c,hc⟩ := hrow k.val (Finset.mem_filter.mp hk).2 p
    refine ⟨c,fun q => ?_⟩
    change T'.U k p q=c*b q
    rw [hU']
    exact hc q
  change Fintype.card ↥(Finset.univ\(pointLabels T∪J))=15 at hcard
  have hh := weak_point2 hT'.reverse.rotate.rotate hq hp hs (by omega) b hb R' hpoint
  rw [hc] at hh
  exact hh

theorem offender_row_cap
    {T : MatrixTape K (Option P) Q S I} (h : T.IsMinimal)
    (hp : Fintype.card P=2) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hr : Fintype.card I=21) (h4 : (pointLabels T).card=4)
    (R : Finset I) (hR : ∀ i∈R,i∉pointLabels T) (b : Q→K) (hb : b≠0)
    (hrow : rowPoint T b R) : R.card≤2 := by
  classical
  let G := Finset.univ\pointLabels T
  have hG : G.card=17 := by
    rw [show G=Finset.univ\pointLabels T from rfl,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,hr,h4]
  have hRG : R⊆G := fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hR i hi⟩
  have hD := offender_lane_dim h.1 hp hq hs hr h4
  have hpair (i j : I) (hi : i∈G) (hj : j∈G) (hi0 : dColumn T i≠0)
      (hj0 : dColumn T j∉K ∙ dColumn T i) : (R\{i,j}).card≤2 :=
    offender_pivot_retained_row_cap h.1 hp hq hs hr h4 R hR b hb hrow i j
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).2 hi0 hj0
  have hmax : R.card≤4 := by
    obtain ⟨i,j,hi,hj,hi0,hj0⟩ := offender_two_pivots_exist hD
    have hh := hpair i j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩) hi0 hj0
    rw [Finset.card_sdiff] at hh
    have ht : (({i,j} : Finset I)∩R).card≤({i,j} : Finset I).card := Finset.card_le_card Finset.inter_subset_left
    have hpairc : ({i,j} : Finset I).card≤2 := by simpa only [Finset.card_singleton] using Finset.card_insert_le i ({j} : Finset I)
    omega
  have houtside : ∃ i∈G\R,dColumn T i≠0 := by
    by_contra hn
    push Not at hn
    have hh := offender_zero_columns_cap h.1 hp hq hs (by omega) (G\R) hn
    rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hRG,hG] at hh
    omega
  obtain ⟨i,hi,hi0⟩ := houtside
  have hiG := (Finset.mem_sdiff.mp hi).1
  have hiR := (Finset.mem_sdiff.mp hi).2
  have hmax' : R.card≤3 := by
    obtain ⟨j,hj,hj0⟩ := offender_pivot_partner hD i (Finset.mem_sdiff.mp hiG).2 hi0
    have hh := hpair i j hiG (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩) hi0 hj0
    have he : R\({i,j} : Finset I)=R.erase j := by
      ext k
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_erase]
      constructor
      · intro h; exact ⟨fun he => h.2 (Or.inr he),h.1⟩
      · intro h
        exact ⟨h.2,fun he => he.elim (fun he => hiR (he ▸ h.2)) h.1⟩
    rw [he] at hh
    have he' := Finset.card_erase_le (s := R) (a := j)
    by_cases hjR : j∈R
    · rw [Finset.card_erase_of_mem hjR] at hh; omega
    · rw [Finset.erase_eq_of_notMem hjR] at hh; omega
  by_contra hn
  have h3 : R.card=3 := by omega
  have hdi : dColumn T i∈outsideLane T (pointLabels T) :=
    dColumn_mem_outsideLane T i (Finset.mem_sdiff.mp hiG).2
  let J := G.filter (fun j => dColumn T j∉K ∙ dColumn T i)
  have hJ : J⊆R := by
    intro j hj
    have ⟨hjG,hj0⟩ := Finset.mem_filter.mp hj
    by_contra hjR
    have hh := hpair i j hiG hjG hi0 hj0
    have he : R\({i,j} : Finset I)=R := by
      ext k
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨fun h => h.1,fun h => ⟨h,fun e => e.elim (fun he => hiR (he ▸ h)) (fun he => hjR (he ▸ h))⟩⟩
    rw [he,h3] at hh
    omega
  have hline := offender_local_line_cap h hp hq hs hr h4 (dColumn T i) hdi hi0
  change 4≤J.card at hline
  have hh := Finset.card_le_card hJ
  omega

#print axioms offender_pivot_partner
#print axioms offender_pivot_retained_row_cap
#print axioms offender_row_cap
end M3Native
