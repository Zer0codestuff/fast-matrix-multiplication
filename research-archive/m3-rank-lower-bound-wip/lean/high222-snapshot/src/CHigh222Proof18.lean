import CHigh222Proof17

/-! Canonical source body: HighDoubleFour -/

/-! Two disjoint same-mode actual stations. The opposite station
pointline is outside each companion plane, hence the four isolated
native blocks are all nonsingular. Physical algebra of [7,10,3]. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]

theorem pointbank_in_normal_plane (p a:(Fin 3 → K)) (hpa:dotProduct p a=0):
    pointBank (Q:=Fin 3) a≤columnBank (dotLin p).ker:=by
  intro M hM j
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hM j)
  rw [←hc]
  exact Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr hpa)

theorem companion_other_station_nonzero {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} (hT:T.BrentExact) (hI:Fintype.card I≤21)
    (a r b s:(Fin 3 → K)) (ha:a≠0) (hr:r≠0) (hb:b≠0) (hs:s≠0)
    (I₀:Finset I) (C:TwinPlaneSplit T a r I₀)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (h3':(activeSlice T (Matrix.vecMulVec b s)).card=3)
    (hdis:Disjoint (activeSlice T (Matrix.vecMulVec a r)) (activeSlice T (Matrix.vecMulVec b s)))
    (hout:∀i∈activeSlice T (Matrix.vecMulVec b s),i∉C.group 0∪C.group 1) (g:Fin 2):
    dotProduct (C.normal g) b≠0:=by
  classical
  intro hz
  let L:=activeSlice T (Matrix.vecMulVec a r)
  let L':=activeSlice T (Matrix.vecMulVec b s)
  let G:=C.group (other g)
  let P:Submodule K (Fin 3 → K):=(dotLin (C.normal g)).ker
  have hP:Module.finrank K P=2:=normal_ker_two _ (C.normalNonzero g)
  have hGL:Disjoint G L:=by
    apply Finset.disjoint_left.mpr
    intro i hi hL
    have hh:i∈C.group 0∪C.group 1:=by
      fin_cases g
      · exact Finset.mem_union_right _ hi
      · exact Finset.mem_union_left _ hi
    exact ((C.exterior i).mp hh).2 hL
  have hGcard:G.card=5:=C.groupCard (other g)
  have h8:(G∪L).card=8:=by rw [Finset.card_union_of_disjoint hGL,hGcard];exact congrArg (5+·) h3
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0<L'.card from by rw [h3'];decide)
  have hnG:j∉G:=by
    intro hi
    apply hout j hj
    fin_cases g
    · exact Finset.mem_union_right _ hi
    · exact Finset.mem_union_left _ hi
  have hnL:j∉L:=fun hi=>Finset.disjoint_left.mp hdis hi hj
  have hjnot:j∉G∪L:=by simp [hnG,hnL]
  let J:=insert j (G∪L)
  have h9:J.card=9:=by rw [show J=insert j (G∪L) from rfl,Finset.card_insert_of_notMem hjnot,h8]
  have hmem:∀i∈J,T.U i∈columnBank P:=by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · apply pointbank_in_normal_plane _ _ hz
      rw [←rankOne_support3_bank hT b s hb hs (by simp) h3']
      exact activeU_mem T _ _ hj
    · rcases Finset.mem_union.mp hi with hi|hi
      · exact C.companion (other g) g (Ne.symm (other_ne g)) i hi
      · apply pointbank_in_normal_plane _ _ (C.normalStationZero g)
        rw [←rankOne_support3_bank hT a r ha hr (by simp) h3]
        exact activeU_mem T _ i hi
  have hcap:=exact_plane_capacity8 hT hI P hP J hmem
  omega

theorem four_double_split_impossible {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} (hT:T.BrentExact) (hI:Fintype.card I≤21)
    (a₀ r₀ a₁ r₁:(Fin 3 → K)) (ha₀:a₀≠0) (hr₀:r₀≠0) (ha₁:a₁≠0) (hr₁:r₁≠0)
    (I₀ I₁:Finset I) (h0:∀i∈I₀,wRow T r₀ i=0) (h1:∀i∈I₁,wRow T.reverse.rotate a₁ i=0)
    (h3:(activeSlice T (Matrix.vecMulVec a₀ r₀)).card=3)
    (h3':(activeSlice T (Matrix.vecMulVec a₁ r₁)).card=3)
    (hdis:Disjoint (activeSlice T (Matrix.vecMulVec a₀ r₀)) (activeSlice T (Matrix.vecMulVec a₁ r₁)))
    (C:TwinPlaneSplit T a₀ r₀ I₀) (D:TwinPlaneSplit T.reverse.rotate r₁ a₁ I₁)
    (he:C.group 0∪C.group 1=D.group 0∪D.group 1):False:=by
  classical
  let N:=C.group 0∪C.group 1
  have hN:N.card=10:=by rw [show N=C.group 0∪C.group 1 from rfl,Finset.card_union_of_disjoint C.groupDisjoint,C.groupCard 0,C.groupCard 1]
  have e0:=activeSlice_reverse_rotate_outer T a₀ r₀
  have e1:=activeSlice_reverse_rotate_outer T a₁ r₁
  have hOut0:∀i∈activeSlice T (Matrix.vecMulVec a₀ r₀),i∉N:=fun i hi h=>((C.exterior i).mp h).2 hi
  have hOut1:∀i∈activeSlice T (Matrix.vecMulVec a₁ r₁),i∉N:=by
    intro i hi hh
    have hh':i∈D.group 0∪D.group 1:=by rw [←he];exact hh
    apply ((D.exterior i).mp hh').2
    exact e1.symm ▸ hi
  have hp:∀g,∃p:(Fin 3 → K),dotProduct p a₁≠0∧∀i∈N,i∉C.group g → leftApply p (T.U i)=0:=by
    intro g
    refine ⟨C.normal g,companion_other_station_nonzero hT hI a₀ r₀ a₁ r₁ ha₀ hr₀ ha₁ hr₁ I₀ C h3 h3' hdis hOut1 g,?_⟩
    intro i hi hg
    obtain ⟨t,ht,hi'⟩:=mem_other_of_union C.group g i hi hg
    have hh:=C.companion t g ht i hi'
    rw [leftApply_eq_vecMul]
    exact (wRow_eq_zero_iff T.rotate (C.normal g) i).mpr hh
  have hq:∀g,∃s:(Fin 3 → K),dotProduct r₀ s≠0∧∀i∈N,i∉D.group g→(T.V i).mulVec s=0:=by
    intro g
    have h3D:(activeSlice T.reverse.rotate (Matrix.vecMulVec r₁ a₁)).card=3:=by rwa [e1]
    have h3D':(activeSlice T.reverse.rotate (Matrix.vecMulVec r₀ a₀)).card=3:=by rwa [e0]
    have hdisD:Disjoint (activeSlice T.reverse.rotate (Matrix.vecMulVec r₁ a₁)) (activeSlice T.reverse.rotate (Matrix.vecMulVec r₀ a₀)):=by rw [e1,e0];exact hdis.symm
    have hout:∀i∈activeSlice T.reverse.rotate (Matrix.vecMulVec r₀ a₀),i∉D.group 0∪D.group 1:=by
      intro i hi hh;rw [e0] at hi
      apply hOut0 i hi
      change i∈C.group 0∪C.group 1
      rw [he];exact hh
    refine ⟨D.normal g,?_,?_⟩
    · rw [dotProduct_comm]
      exact companion_other_station_nonzero hT.reverse.rotate hI r₁ a₁ r₀ a₀ hr₁ ha₁ hr₀ ha₀ I₁ D h3D h3D' hdisD hout g
    · intro i hi hg
      have hiD:i∈D.group 0∪D.group 1:=by rw [←he];exact hi
      obtain ⟨t,ht,hi'⟩:=mem_other_of_union D.group g i hiD hg
      have hh:=D.companion t g ht i hi'
      have hz: wRow T.reverse.rotate.rotate (D.normal g) i=0:=
        (wRow_eq_zero_iff T.reverse.rotate.rotate (D.normal g) i).mpr hh
      funext j
      simpa [wRow,MatrixTape.reverse,MatrixTape.rotate,Matrix.vecMul,Matrix.mulVec,dotProduct,mul_comm] using congrFun hz j
  have hNative:activeSlice T (Matrix.vecMulVec a₁ r₀)⊆N:=by
    intro i hi
    by_contra hn
    have hg:T.gamma (Matrix.vecMulVec a₁ r₀) i≠0:=by simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using hi
    by_cases hI:i∈I₀
    · exact hg (by rw [gamma_outer_wRow,h0 i hI,zero_dotProduct])
    · by_cases hJ:i∈I₁
      · have hz: (T.W i).mulVec a₁=0:=by rw [←transpose_rightCol T a₁ i];exact h1 i hJ
        exact hg (by rw [gamma_rightCol,hz,zero_dotProduct])
      · have hi0:i∈activeSlice T (Matrix.vecMulVec a₀ r₀):=by
          by_contra hh;exact hn ((C.exterior i).mpr ⟨hI,hh⟩)
        have hi1:i∈activeSlice T (Matrix.vecMulVec a₁ r₁):=by
          by_contra hh
          apply hn
          change i∈C.group 0∪C.group 1
          rw [he]
          exact (D.exterior i).mpr ⟨hJ,fun he=>hh (e1 ▸ he)⟩
        exact Finset.disjoint_left.mp hdis hi0 hi1
  exact four_cells_impossible hT a₁ r₀ C.group D.group he C.groupDisjoint D.groupDisjoint hN hNative hp hq

#print axioms companion_other_station_nonzero
#print axioms four_double_split_impossible
end M3High222
