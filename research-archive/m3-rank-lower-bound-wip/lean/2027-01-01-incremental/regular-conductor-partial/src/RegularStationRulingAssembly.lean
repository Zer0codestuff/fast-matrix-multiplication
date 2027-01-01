import RegularI4Q5Projection
import RegularStationBinaryResponse
import RegularRulingWord
/-! Native rank-one normal connector on the exact I4 profile: a
nonzero exceptional-ruling word, genuine injective input response,
and the identically singular binary response pencil. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I4_unique_extra_outside_station
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a s:Fin 3→K) (ha:a≠0) (hs:s≠0) (G:Finset I) (hG:(Gᶜ).card=4)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta) :
    ∃ e:I,e∉activeSlice T (Matrix.vecMulVec a s)∧e∉G∧
      (∀ i∉G,i≠e→i∈activeSlice T (Matrix.vecMulVec a s))∧T.U e∉pointBank a:=by
  classical
  let J0:=activeSlice T (Matrix.vecMulVec a s)
  have hJ0:J0.card=3:=h3
  have hd:(Gᶜ\J0).card=1:=by rw [Finset.card_sdiff_of_subset (show J0⊆Gᶜ from hsub),hG,hJ0]
  obtain ⟨e,he⟩:=Finset.card_eq_one.mp hd
  have heJ:e∈Gᶜ\J0:=by rw [he];simp
  have heG:e∉G:=Finset.mem_compl.mp (Finset.mem_sdiff.mp heJ).1
  have he0:e∉J0:=(Finset.mem_sdiff.mp heJ).2
  have hcover:∀ i∉G,i≠e→i∈J0:=by
    intro i hi hne
    by_contra hn
    have hh:i∈Gᶜ\J0:=Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hi,hn⟩
    rw [he] at hh
    exact hne (Finset.mem_singleton.mp hh)
  have hx:(T.U e).mulVec eta∉K∙a:=by
    intro hx
    have hh:=hcap a ha (insert e J0) (fun i hi=>by
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hx
      · exact station_eval_point_membership h eta a s ha hs h3 i hi)
    rw [Finset.card_insert_of_notMem he0] at hh
    omega
  refine ⟨e,he0,heG,hcover,fun hu=>hx ?_⟩
  rw [show (T.U e).mulVec eta=∑ q,eta q•(fun p=>T.U e p q) by funext p;simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]]
  exact Submodule.sum_mem _ (fun j hj=>Submodule.smul_mem _ _ (hu j))

structure RegularRulingWitness
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (wf wg:partialSecondConductor T eta G)
    (a k:Fin 3→K) (axes:Fin 2→Fin 3) where
  b0:Fin 2→K
  hb0:b0≠0
  hR:∀ i:G,(T.W i.val).mulVec a∈K∙k∨partialWordVector T eta G wf wg i∈K∙b0
  hw:rulingWord T eta G wf wg b0≠0
  hi:Function.Injective (PartialRepInU T eta G hB (rulingWord T eta G wf wg b0))
  hdet:∀ theta,(binaryResponseAt T eta G hB (rulingWord T eta G wf wg b0) axes theta).det=0

theorem RegularResponseRows.q5_I4_projected_ruling_witness
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I) (hG:(Gᶜ).card=4)
    (hB:Function.Injective (partialBetaLin T G)) (a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB k wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB k wg).val=Matrix.vecMulVec k c.g)
    (hzero:∀ (w : partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB k w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hgen:FixedResponderMomentGeneric T eta a k) (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hCross:FixedCrossRankGeneric T eta a k) (hIgen:InactiveColumnGeneric T.V eta)
    (hnz : ∀ u : Fin 3→K,u≠0→∀ B : Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (axes:Fin 2→Fin 3) (hkaxes:∀ p,k (axes p)=0)
    (hL:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))≤3) :
    Nonempty (RegularRulingWitness T eta G hB wf wg a k axes):=by
  obtain ⟨l,hl,b0,hb0,hR0⟩:=c.q5_projected_rank_three_two_rulings heta G hB a s k k ha hs hk hsub wf wg hf hg hzero hV hgen hm hCross hL
  have hh:=c.projected_two_ruling_left_special heta G hB a k k l ha hk hl wf wg hf hg hV hgen hm b0 hb0 hR0
  have hR:∀ i:G,(T.W i.val).mulVec a∈K∙k∨partialWordVector T eta G wf wg i∈K∙b0:=by simpa only [hh] using hR0
  let w:=rulingWord T eta G wf wg b0
  have hw:w≠0:=c.rulingWord_nonzero G hB k hk wf wg hf hg b0 hb0
  have hi:=partialRep_word_input_injective T eta k G hB w hw hnz hm (hzero w)
  obtain ⟨e,he0,heG,hcover,hU⟩:=I4_unique_extra_outside_station h eta a s ha hs G hG h3 hsub hcap
  obtain ⟨b,d,hbd,hrecip⟩:=rankOne_support3_reciprocal h a s ha hs (by simp) h3
  obtain ⟨hdir,hpair⟩:=c.station_projective_directions heta hIgen a s hs b d (fun j=>(hbd j).2) hrecip
  have hplane (j:(activeSlice T (Matrix.vecMulVec a s))) (q:Fin 2):
      ((PartialRep T eta G hB (unitVec (axes q)) w).val.mulVec (d j))∈(K∙k)⊔(K∙(T.W j.val).mulVec a):=
    station_response_plane_of_retained_zero h a s k ha hs G hG h3 hsub e he0 heG hcover hU b d (fun j=>(hbd j).1) hrecip _
      (fun r hr i hi=>rulingWord_retained_zero T eta G hB a k wf wg b0 hR (unitVec (axes q)) r hr i hi) j
  have hd:=c.binary_response_station_roots heta G hB w axes k a s hkaxes h3 d hdir hpair hplane
  exact ⟨⟨b0,hb0,hR,hw,hi,hd⟩⟩

#print axioms I4_unique_extra_outside_station
#print axioms RegularResponseRows.q5_I4_projected_ruling_witness
end M3Atoms
