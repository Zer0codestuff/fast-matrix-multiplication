import RegularI5RankTwoPureFrame
/-! In the direct projected half-bank, station evaluation has common
left direction (the station's annihilator in the binary physical
space). Rank two therefore forces distinct projective right groups.
The actual single pure group kernel has its left response zero. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def semiStationLeft (a:Fin 3→K) (W:Matrix (Fin 3) (Fin 3) K):Fin 2→K:=
  fun p=>(W.mulVec a) (semiAxes p)

theorem semi_station_left_axis_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec 2)=0):s 2=0:=by
  obtain ⟨b,d,hFrame,hRec⟩:=rankOne_support3_reciprocal h a s ha hs (by simp) h3
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0<(activeSlice T (Matrix.vecMulVec a s)).card)
  let j:activeSlice T (Matrix.vecMulVec a s):=⟨i,hi⟩
  have hd:d j≠0:=by
    intro hz
    have hh:=hRec j j
    rw [hz,zero_dotProduct,mul_zero,if_pos rfl] at hh
    exact zero_ne_one hh
  have he:=hV i (Finset.mem_compl.mp (hsub hi))
  rw [(hFrame j).2,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at he
  have hs0:= (smul_eq_zero.mp he).resolve_right hd
  simpa [unitVec,dotProduct_single_one] using hs0

theorem semiHalfEval_dyad (a:Fin 3→K) (ha:a 2=0)
    (W:Matrix (Fin 3) (Fin 3) K) (v:Fin 2→K):
    semiHalfEval a (Matrix.vecMulVec (semiHalfLeft W) v)=Matrix.vecMulVec (semiStationLeft a W) v:=by
  ext p q
  change (∑j:Fin 2,a (semiAxes j)* (W (semiAxes p) (semiAxes j)*v q))=(W.mulVec a) (semiAxes p)*v q
  simp [semiAxes,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three,ha]
  ring

theorem semi_station_left_common_line
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I)
    (a s:Fin 3→K)(ha:a 2=0)(hs:s≠0)(hs2:s 2=0)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ):
    ∃ l:Fin 2→K,l≠0∧∀ i∈G,semiStationLeft a (T.W i)∈K∙l:=by
  classical
  let r:Fin 2→K:=![s 0,s 1]
  have hr:r≠0:=by
    intro hz
    apply hs
    funext j
    fin_cases j
    · exact congrFun hz 0
    · exact congrFun hz 1
    · exact hs2
  let H:=(dotLin r).ker
  have hH:Module.finrank K H=1:=by
    have hh:=nonzeroForm_ker_finrank (dotLin r) (fun hz=>hr (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K H+1=2 at hh
    omega
  have hN:H≠⊥:=by intro he;rw [he,finrank_bot] at hH;omega
  obtain ⟨l,hl,hl0⟩:=(Submodule.ne_bot_iff _).mp hN
  have he:H=K∙l:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hl) (by rw [hH,finrank_span_singleton hl0]) |>.symm
  refine ⟨l,hl0,fun i hi=>?_⟩
  rw [←he]
  apply LinearMap.mem_ker.mpr
  have hγ:T.gamma (Matrix.vecMulVec a s) i=0:=by
    by_contra hn
    exact (Finset.mem_compl.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))) hi
  rw [gamma_outer_wRow] at hγ
  change dotProduct r (semiStationLeft a (T.W i))=0
  have hh:dotProduct s ((T.W i).mulVec a)=0:=by
    rw [Matrix.dotProduct_mulVec]
    exact hγ
  simpa [r,semiStationLeft,semiAxes,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three,hs2] using hh

theorem SemiHalfGroupFrame.station_eval_dyad_range
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit} {G:Finset I}
    (FR:SemiHalfGroupFrame c G) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hg:(PartialRep T eta G hB (unitVec 2) wg).val=Matrix.vecMulVec (unitVec 2) c.g)
    (hm:∀ i∈G,T.maskLin eta (unitVec 2) i≠0)
    (a:Fin 3→K)(ha:a 2=0):
    ((partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg)).map (projectedPairEval a)=
      (selectorDyadMap (fun j=>semiStationLeft a (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 2)))).range:=by
  let F:=selectorDyadMap (fun j=>semiHalfLeft (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 2)))
  have he:(semiHalfEval a).comp F=selectorDyadMap (fun j=>semiStationLeft a (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 2))):=by
    apply LinearMap.ext
    intro x
    change semiHalfEval a (∑j,x j•Matrix.vecMulVec (semiHalfLeft (T.W (FR.e j))) (c.project ((T.V (FR.e j)).mulVec (unitVec 2))))=_
    rw [map_sum]
    simp only [map_smul,semiHalfEval_dyad a ha]
    rfl
  rw [←semiHalfEval_commute a ha,Submodule.map_comp,FR.projected_half_range hB wf wg hf hg hm,←LinearMap.range_comp,he]

#print axioms semi_station_left_axis_zero
#print axioms semiHalfEval_dyad
#print axioms semi_station_left_common_line
#print axioms SemiHalfGroupFrame.station_eval_dyad_range
end M3Atoms
