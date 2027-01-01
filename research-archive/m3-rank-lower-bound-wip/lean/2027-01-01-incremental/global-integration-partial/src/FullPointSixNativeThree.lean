import FullPointSixSupport
import FullPointSixProjection
import FullPointSixRowGuard
import FoundationIntegration

/-! No exactly ten-term native three-space supported in a physical
column plane can occur inside an exact length21 tape. The one-pivot
projection, repeated-ray fullpoint4 obstruction, and distinct-ray
no4 obstruction are independent of sharp ordinary span4. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Native M3PlaneFilter M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem projected_outerFrameSupport_map
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (T':MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Sum I (Fin 3×Fin 3)))
    (G:Finset I) (d:I) (hd:d∉G)
    (hbeta:∀ i,i≠d→∀ B,T'.beta B (Sum.inl i)=T.beta B i)
    (u r:Fin 3→Fin 3→K) (J:Finset (Fin 3)) :
    outerFrameSupport T' (G.map Function.Embedding.inl) u r J=
      (outerFrameSupport T G u r J).map Function.Embedding.inl := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxG,hactive⟩:=Finset.mem_filter.mp hx
    obtain ⟨i,hiG,rfl⟩:=Finset.mem_map.mp hxG
    have hid:i≠d:=fun he=>hd (he ▸ hiG)
    apply Finset.mem_map.mpr
    refine ⟨i,Finset.mem_filter.mpr ⟨hiG,?_⟩,rfl⟩
    obtain ⟨j,hj,hj0⟩:=hactive
    exact ⟨j,hj,by
      change T'.beta (outerFrameTest u r j) (Sum.inl i)≠0 at hj0
      rwa [hbeta i hid] at hj0⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
    obtain ⟨hiG,hactive⟩:=Finset.mem_filter.mp hi
    have hid:i≠d:=fun he=>hd (he ▸ hiG)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_map.mpr ⟨i,hiG,rfl⟩,?_⟩
    obtain ⟨j,hj,hj0⟩:=hactive
    exact ⟨j,hj,by
      change T'.beta (outerFrameTest u r j) (Sum.inl i)≠0
      rwa [hbeta i hid]⟩

theorem native_three_plane_support_many_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact) (hi:Fintype.card I≤21)
    (p:Fin 3→K) (hp:p≠0) (E:Submodule K (FullPointMat K)) (he:Module.finrank K E=3)
    (hplane:∀ B∈E,leftApply p B=0) (G:Finset I) (hG:G.card≤10)
    (hE:supported T.rotate.rotate G E) (hactive:∀ i∈G,∃ B∈E,T.beta B i≠0) : False := by
  obtain ⟨d,hd,j,hj,hG10⟩:=native_plane_three_projection_single T h hi p hp E he hplane G hG hE
  obtain ⟨T',h',hE',hU,hW,hbeta⟩:=projected_nine_tape T h p E hplane G hE d j hj
  let G0:=G\{d}
  let G':Finset (Sum I (Fin 3×Fin 3)):=G0.map Function.Embedding.inl
  have hd0:d∉G0:=by simp [G0]
  have hG0:G0.card=9:=by simp [G0,Finset.card_sdiff,Finset.inter_eq_left.mpr
    (Finset.singleton_subset_iff.mpr hd),hG10]
  have hG'9:G'.card=9:=by simp [G',hG0]
  have hrAgg:=projected_nine_rowAggregate_full T h hi T' h' G0 hG0 E he hE' hU
  have hmass:=row_mass_to_V h'.rotate.rotate G' E hE'
  change Fintype.card (Fin 3)*Module.finrank K (rowAggregate E)≤Module.finrank K (activeU T' G') at hmass
  rw [Fintype.card_fin,hrAgg] at hmass
  have hU9:Module.finrank K (activeU T' G')=9:=by
    have hh:=activeU_finrank_le T' G'
    omega
  obtain ⟨v,u,hv,hu,hEval⟩:=exact_nine_rankOne_eval_frame T' h' G' E hE' hG'9 hU9 hrAgg
  obtain ⟨r,hr,hdual,hSpan⟩:=native_three_outer_frame E he v u hv hu hEval
  let B:=outerFrameTest u r
  have hB(k:Fin 3):B k∈E:=by rw [hSpan];exact Submodule.subset_span ⟨k,rfl⟩
  have hW0:=projected_nine_W_nonzero T' h' G' hG'9 E he hE'
  let S:=outerFrameSupport T G0 u r
  have hMap(J:Finset (Fin 3)):outerFrameSupport T' G' u r J=(S J).map Function.Embedding.inl:=
    projected_outerFrameSupport_map T T' G0 d hd0 hbeta u r J
  have hLower(J:Finset (Fin 3)):3*J.card≤(S J).card:=by
    have hh:=outerFrameSupport_lower T' h' G' u r J hu hr
      (fun k hk i hi=>hE' (B k) (hB k) i hi)
    rwa [hMap,Finset.card_map] at hh
  have hSub(J:Finset (Fin 3)):S J⊆G0:=Finset.filter_subset _ _
  have hcol(i:I)(hiG:i∈G0)(k:Fin 3)(hk:T.beta (B k) i≠0):
      T'.W (Sum.inl i)∈columnBank (K∙u k) := by
    let x:↥G':=⟨Sum.inl i,Finset.mem_map.mpr ⟨i,hiG,rfl⟩⟩
    have hid:i≠d:=fun hz=>hd0 (hz ▸ hiG)
    have hβ:T'.beta (B k) x.val≠0:=by simpa [x,hbeta i hid] using hk
    exact outer_projection_active_column T' h' G' E hE'
      (by simpa using hG'9) (hU9.trans hG'9.symm) (u k) (r k) (hB k) x hβ
  have hRays(k l:Fin 3)(hkl:k≠l):K∙u k≠K∙u l := by
    intro hline
    let J:Finset (Fin 3):={k,l}
    have hcJ:J.card=2:=by simp [J,hkl]
    have h6:=hLower J
    have hS:∀ i∈S J,T.W i-(leftApply p (T.W i) j/leftApply p (T.W d) j) • T.W d∈columnBank (K∙u k):=by
      intro i hi
      obtain ⟨hiG,hact⟩:=Finset.mem_filter.mp hi
      obtain ⟨a,ha,hβ⟩:=hact
      have hh:=hcol i hiG a hβ
      rw [hW] at hh
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hh
      · have hea:a=l:=Finset.mem_singleton.mp ha
        subst a
        rwa [hline]
    have h5:=graph_pivot_common_col_capacity T h hi (u k) (hu k) d (S J)
      (fun h=>hd0 (hSub J h)) _ hS
    omega
  have hDisjoint(k:Fin 3):Disjoint (S {k}) (S (Finset.univ\{k})) := by
    apply Finset.disjoint_left.mpr
    intro i hi1 hi2
    obtain ⟨hiG,hact1⟩:=Finset.mem_filter.mp hi1
    obtain ⟨a,ha,hβa⟩:=hact1
    have hea:a=k:=Finset.mem_singleton.mp ha
    subst a
    obtain ⟨_,hact2⟩:=Finset.mem_filter.mp hi2
    obtain ⟨l,hl,hβl⟩:=hact2
    have hkl:k≠l:=by intro heq;apply (Finset.mem_sdiff.mp hl).2;simp [←heq]
    have hz:=common_col_banks_inter_zero (u k) (u l) (hu k) (hu l) (hRays k l hkl)
      (T'.W (Sum.inl i)) (hcol i hiG k hβa) (hcol i hiG l hβl)
    exact hW0 (Sum.inl i) (Finset.mem_map.mpr ⟨i,hiG,rfl⟩) hz
  have hThree(k:Fin 3):(S {k}).card=3:=by
    have h1:=hLower {k}
    have h2:=hLower (Finset.univ\{k})
    have h3:=Finset.card_le_card (Finset.union_subset (hSub {k}) (hSub (Finset.univ\{k})))
    rw [Finset.card_union_of_disjoint (hDisjoint k),hG0] at h3
    have hc:(Finset.univ\{k}).card=2:=by
      rw [Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,Finset.card_singleton]
    rw [hc] at h2
    simp at h1
    omega
  have hNo:=noSupportFour_length21 h.rotate.rotate (by decide) (by decide) (by decide) hi
  have hzero(k:Fin 3):T.beta (B k) d=0 := by
    by_contra hn
    have hs:activeSlice T.rotate.rotate (B k)=insert d (S {k}) := by
      ext i
      constructor
      · intro hiA
        have hβ:T.beta (B k) i≠0:=(Finset.mem_filter.mp hiA).2
        have hiG:i∈G:=by by_contra hn;exact hβ (hE (B k) (hB k) i hn)
        by_cases heq:i=d
        · exact Finset.mem_insert.mpr (Or.inl heq)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hiG,by simpa using heq⟩,k,Finset.mem_singleton_self _,hβ⟩))
      · intro hiA
        rcases Finset.mem_insert.mp hiA with rfl|hiS
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
        · obtain ⟨_,a,ha,hβ⟩:=Finset.mem_filter.mp hiS
          have hea:a=k:=Finset.mem_singleton.mp ha
          subst a
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hβ⟩
    have hfour:(activeSlice T.rotate.rotate (B k)).card=4:=by
      rw [hs,Finset.card_insert_of_notMem (fun hh=>hd0 (hSub {k} hh)),hThree]
    exact hNo (u k) (r k) (hu k) (hr.ne_zero k) hfour
  obtain ⟨C,hC,hC0⟩:=hactive d hd
  have hle:E≤((LinearMap.proj d).comp T.betaLin).ker:=by
    rw [hSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact hzero k
  exact hC0 (LinearMap.mem_ker.mp (hle hC))

set_option pp.fullNames true
#print axioms projected_outerFrameSupport_map
#print axioms native_three_plane_support_many_impossible
end M3Integration
