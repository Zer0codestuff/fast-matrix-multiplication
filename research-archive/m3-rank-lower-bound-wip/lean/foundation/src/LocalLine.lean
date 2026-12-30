import Offender
/-! The local line cap needed by the length-21 strong point-capacity
argument: any line in the removed-column plane leaves at least four
literal coefficients outside it. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S]

noncomputable def lineOut (T : MatrixTape K (Option P) Q S I) (w : S→K) : Finset I := by
  classical
  exact (Finset.univ\pointLabels T).filter (fun i => dColumn T i∉K ∙ w)

theorem offender_local_line_cap
    {T : MatrixTape K (Option P) Q S I} (h : T.IsMinimal)
    (hp : Fintype.card P=2) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hr : Fintype.card I=21) (h4 : (pointLabels T).card=4)
    (w : S→K) (hw : w∈outsideLane T (pointLabels T)) (hw0 : w≠0) :
    4≤(lineOut T w).card := by
  classical
  let I0 := pointLabels T
  let G := Finset.univ\I0
  let D := outsideLane T I0
  let L := K ∙ w
  let J := G.filter (fun i => dColumn T i∉L)
  change 4≤J.card
  by_contra hn
  have hJ3 : J.card≤3 := by omega
  have hD : Module.finrank K D=2 := offender_lane_dim h.1 hp hq hs hr h4
  have hL : L≤D := (Submodule.span_singleton_le_iff_mem _ _).mpr hw
  have hLd : Module.finrank K L=1 := finrank_span_singleton hw0
  have hlt : L<D := lt_of_le_of_ne hL (fun he => by rw [he,hD] at hLd; omega)
  obtain ⟨v,hv,hvL⟩ := exists_mem_notMem_of_lt hlt
  obtain ⟨f,hfv,hLf⟩ := Submodule.exists_le_ker_of_notMem hvL
  have he : D⊓f.ker=L := by
    symm
    apply Submodule.eq_of_le_of_finrank_le (le_inf hL hLf)
    have hh : D⊓f.ker<D := lt_of_le_of_ne inf_le_left (fun he =>
      hfv (LinearMap.mem_ker.mp (show v∈D⊓f.ker from he.symm ▸ hv).2))
    have hd := Submodule.finrank_lt_finrank_of_lt hh
    omega
  obtain ⟨r,hrf⟩ := dotLin_surjective f
  have hzero (i : I) (hi : i∈G) : dotProduct r (dColumn T i)=0 ↔ dColumn T i∈L := by
    have hdi := dColumn_mem_outsideLane T i (Finset.mem_sdiff.mp hi).2
    have hh := LinearMap.congr_fun hrf (dColumn T i)
    change dotProduct r (dColumn T i)=f (dColumn T i) at hh
    rw [hh]
    constructor
    · intro h0
      exact he ▸ (show dColumn T i∈D⊓f.ker from ⟨hdi,LinearMap.mem_ker.mpr h0⟩)
    · intro h0
      exact LinearMap.mem_ker.mp (hLf h0)
  have hJn : J.Nonempty := by
    by_contra hn
    have hsub : D≤L := by
      apply Submodule.span_le.mpr
      rintro x ⟨i,rfl⟩
      by_contra hnot
      exact hn ⟨i,Finset.mem_filter.mpr ⟨i.property,hnot⟩⟩
    exact hvL (hsub hv)
  have hJsub : J⊆G := Finset.filter_subset _ _
  have hJnz (i : I) (hi : i∈J) : dotProduct r (dColumn T i)≠0 :=
    fun h0 => (Finset.mem_filter.mp hi).2 ((hzero i (hJsub hi)).mp h0)
  let c : I→K := fun i => if i∈J then dotProduct r (dColumn T i) else 0
  have hcn (i : I) (hi : i∈J) : c i≠0 := by simp [c,hi,hJnz i hi]
  have hcs (i : I) (hi : c i≠0) : i∈J := by
    by_contra hn
    exact hi (by simp [c,hn])
  have hrel (p : P) (q q' : Q) (s : S) :
      ∑ i∈J,c i*barU T i p q*T.V i q' s=0 := by
    simp_rw [c]
    have hh : (∑ i∈J,(if i∈J then dotProduct r (dColumn T i) else 0)*barU T i p q*T.V i q' s) =
        ∑ i∈J,dotProduct r (dColumn T i)*barU T i p q*T.V i q' s := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [hi]
    rw [hh]
    rw [← projected_slice_relation h.1 r p q q' s]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    by_cases hI : i∈I0
    · have hz := pointLabels_zero T i hI
      simp [hz]
    · have hG : i∈G := Finset.mem_sdiff.mpr ⟨hi,hI⟩
      have hL : dColumn T i∈L := by
        by_contra hn
        exact hnot (Finset.mem_filter.mpr ⟨hG,hn⟩)
      simp [(hzero i hG).mpr hL]
  let x : I→(P×Q)→K := fun i p => c i*barU T i p.1 p.2
  let y : I→(Q×S)→K := fun i p => T.V i p.1 p.2
  have hx (i : I) (hi : i∈J) : x i≠0 := by
    intro he
    apply outside_point_nonzero T i (Finset.mem_sdiff.mp (hJsub hi)).2
    ext p q
    have hh := congrFun he (p,q)
    change c i*barU T i p q=0 at hh
    exact (mul_eq_zero.mp hh).resolve_left (hcn i hi)
  have hy (i : I) (_ : i∈J) : y i≠0 := by
    intro he
    apply minimal_V_nonzero h i
    ext q s
    exact congrFun he (q,s)
  have hxy : ∀ p q,∑ i∈J,x i p*y i q=0 := fun p q => hrel p.1 p.2 q.1 q.2
  rcases finite_short_relation J x y hJn hJ3 hx hy hxy with hV|hU
  · obtain ⟨i,hi,hV⟩ := hV
    have hV' : ∀ j∈J,∃ d : K,T.V j=d • T.V i := by
      intro j hj
      obtain ⟨d,hd⟩ := hV j hj
      exact ⟨d,by ext q s; exact congrFun hd (q,s)⟩
    choose d hd using hV'
    let d' : I→K := fun j => if hj : j∈J then d j hj else 0
    have hV'' (j : I) (hj : c j≠0) : T.V j=d' j • T.V i := by
      have hji := hcs j hj
      simp [d',hji,hd j hji]
    have hY : y i≠0 := hy i hi
    obtain ⟨p0,hp0⟩ := exists_nonzero_coord hY
    have hk : dropRowLin (∑ i,(c i*d' i) • T.U i)=0 := by
      ext p q
      simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      have hsum : (∑ j : I,c j*d' j*barU T j p q)=∑ j∈J,c j*d' j*barU T j p q := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j hj hjJ
        simp [c,hjJ]
      have hh := hrel p q p0.1 p0.2
      have he : (∑ j∈J,c j*barU T j p q*T.V j p0.1 p0.2)=
          (∑ j∈J,c j*d' j*barU T j p q)*T.V i p0.1 p0.2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hV'' j (hcn j hj)]
        change c j*barU T j p q*(d' j*T.V i p0.1 p0.2)=_
        ring
      rw [he] at hh
      have hh0 := (mul_eq_zero.mp hh).resolve_right hp0
      change (∑ j : I,c j*d' j*barU T j p q)=0
      rw [hsum,hh0]
    have hcap : ∀ T' : MatrixTape K (Option P) Q S I,T'.IsMinimal→
        (T'.kernelLabels (dropRowLin : Matrix (Option P) Q K →ₗ[K] Matrix P Q K)).card≤4 :=
      fun T' h' => pointLabels_cap T' h'.1 hp hq hs (by omega)
    exact h.commonV_kernel_contradiction (dropRowLin : Matrix (Option P) Q K →ₗ[K] Matrix P Q K)
      4 hcap h4 i c d' (T.V i) (hcn i hi)
      (outside_point_nonzero T i (Finset.mem_sdiff.mp (hJsub hi)).2) hV'' hk
  · obtain ⟨hJexact,i,hi,hU⟩ := hU
    have hprop (a b : I) (ha : a∈J) (hb : b∈J) : ∃ k : K,barU T b=k • barU T a := by
      obtain ⟨d,hd⟩ := hU a ha
      obtain ⟨e,he⟩ := hU b hb
      have hd0 : d≠0 := by
        intro hz
        exact hx a ha (by rw [hd,hz,zero_smul])
      refine ⟨e*c a/(d*c b),?_⟩
      ext p q
      have hda := congrFun hd (p,q)
      have heb := congrFun he (p,q)
      change c a*barU T a p q=d*(c i*barU T i p q) at hda
      change c b*barU T b p q=e*(c i*barU T i p q) at heb
      change barU T b p q=e*c a/(d*c b)*barU T a p q
      field_simp [hd0,hcn b hb]
      linear_combination d*heb-e*hda
    have hGc : G.card=17 := by
      change (Finset.univ\I0).card=17
      rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,hr,h4]
    have hGJc : (G\J).card=14 := by
      rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hJsub,hGc,hJexact]
    have hstat : ∃ j∈G\J,dColumn T j≠0 := by
      by_contra hn
      push Not at hn
      have hh := offender_zero_columns_cap h.1 hp hq hs (by omega) (G\J) hn
      omega
    obtain ⟨j0,hj0,hj00⟩ := hstat
    have hj0G := (Finset.mem_sdiff.mp hj0).1
    have hj0J := (Finset.mem_sdiff.mp hj0).2
    have hdL : dColumn T j0∈L := by
      by_contra hn
      exact hj0J (Finset.mem_filter.mpr ⟨hj0G,hn⟩)
    have hiL : dColumn T i∉L := (Finset.mem_filter.mp hi).2
    have hji : j0≠i := fun he => hj0J (he.symm ▸ hi)
    let Jp : Finset I := {j0,i}
    have hli : LinearIndependent K (fun j : {j // j∈Jp} => dColumn T j) := by
      change LinearIndepOn K (dColumn T) (↑Jp : Set I)
      rw [show (↑Jp : Set I)={j0,i} by simp [Jp]]
      apply (linearIndepOn_pair_iff _ hji hj00).mpr
      intro b he
      exact hiL (he ▸ L.smul_mem b hdL)
    obtain ⟨T',hT',hU',_⟩ := h.1.exists_pivot_rectangle I0 Jp
      (fun i hi p q => congrFun (congrFun (pointLabels_zero T i hi) p) q) hli
    have hdis : Disjoint I0 Jp := by
      apply Finset.disjoint_left.mpr
      intro j hj hJp
      simp only [Jp,Finset.mem_insert,Finset.mem_singleton] at hJp
      rcases hJp with rfl|rfl
      · exact (Finset.mem_sdiff.mp hj0G).2 hj
      · exact (Finset.mem_sdiff.mp (hJsub hi)).2 hj
    have hcard : Fintype.card ↥(Finset.univ\(I0∪Jp))=15 := by
      rw [Fintype.card_coe,Finset.card_sdiff,Finset.inter_univ,Finset.card_union_of_disjoint hdis,
        Finset.card_univ,hr,h4,show Jp.card=2 by simp [Jp,hji]]
    have hrem : 1<(J.erase i).card := by rw [Finset.card_erase_of_mem hi,hJexact]; omega
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hrem
    have haJ := (Finset.mem_erase.mp ha).2
    have hbJ := (Finset.mem_erase.mp hb).2
    have haR : a∈Finset.univ\(I0∪Jp) := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro he
      rcases Finset.mem_union.mp he with he|he
      · exact (Finset.mem_sdiff.mp (hJsub haJ)).2 he
      · simp only [Jp,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl
        · exact hj0J haJ
        · exact (Finset.mem_erase.mp ha).1 rfl
    have hbR : b∈Finset.univ\(I0∪Jp) := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro he
      rcases Finset.mem_union.mp he with he|he
      · exact (Finset.mem_sdiff.mp (hJsub hbJ)).2 he
      · simp only [Jp,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl
        · exact hj0J hbJ
        · exact (Finset.mem_erase.mp hb).1 rfl
    obtain ⟨k,hk⟩ := hprop a b haJ hbJ
    have he : T'.rotate.W ⟨b,hbR⟩=k • T'.rotate.W ⟨a,haR⟩ := by
      ext p q
      change T'.U ⟨b,hbR⟩ p q=k*T'.U ⟨a,haR⟩ p q
      rw [hU',hU']
      exact congrFun (congrFun hk p) q
    exact rect_W_no_proportional hT'.rotate hq hs hp (by omega)
      ⟨a,haR⟩ ⟨b,hbR⟩ (fun he => hab (congrArg Subtype.val he)) k he

#print axioms offender_local_line_cap
end M3Native
