import RegularI5BinaryChartProbe
/-! Full-product two-extra fixed chart: the projected dyad rank-one
ruling yields a nonzero response with a singular binary pencil. The
full q6 pair makes this impossible by the two true-word probes. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.fixed_I5_rank_one_eval_ruling
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y) (heta:eta≠0)
    (G:Finset I) (hG:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (a s:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (e f:I) (hef:e≠f)
    (heJ:e∉activeSlice T (Matrix.vecMulVec a s)) (hfJ:f∉activeSlice T (Matrix.vecMulVec a s))
    (heG:e∉G) (hfG:f∉G)
    (hcover:∀ i∉G,i≠e→i≠f→i∈activeSlice T (Matrix.vecMulVec a s))
    (hind:LinearIndependent K ![(pointBank a).mkQ (T.U e),(pointBank a).mkQ (T.U f)])
    (axes:Fin 2→Fin 3) (j:Fin 3) (haxes:∀ p,axes p≠j)
    (hcoverAxes:∀ p:Fin 3,p=j∨∃ i,axes i=p)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec j) wf).val=Matrix.vecMulVec (unitVec j) c.f)
    (hg:(PartialRep T eta G hB (unitVec j) wg).val=Matrix.vecMulVec (unitVec j) c.g)
    (hIgen:InactiveColumnGeneric T.V eta) (hVnz:∀ i,T.V i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=6)
    (hL:Module.finrank K (((partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg)).map (projectedPairEval a))≤1):
    ∃ w:partialSecondConductor T eta G,w≠0∧∀ theta,(binaryResponseAt T eta G hB w axes theta).det=0:=by
  let k:=unitVec (K:=K) j
  have hb(i:G):partialWordVector T eta G wf wg i≠0:=by
    intro hz
    have hh:=c.full_partial_no_inactive heta G hB hq hIgen hVnz i wf wg hframe
    exact hh.elim (fun h=>h (congrFun hz 0)) (fun h=>h (congrFun hz 1))
  obtain ⟨b0,hb0,hR⟩:=projected_eval_rank_one_right_ruling T eta a G axes j hcoverAxes wf wg hb hL
  let w:=rulingWord T eta G wf wg b0
  have hw:w≠0:=c.rulingWord_nonzero G hB k (unitVec_nonzero j) wf wg hf hg b0 hb0
  obtain ⟨b,d,hbd,hrecip⟩:=rankOne_support3_reciprocal h a s ha hs (by simp) h3
  obtain ⟨hdir,hpair⟩:=c.station_projective_directions heta hIgen a s hs b d (fun i=>(hbd i).2) hrecip
  have hp (i:(activeSlice T (Matrix.vecMulVec a s))) (q:Fin 2):
      ((PartialRep T eta G hB (unitVec (axes q)) w).val.mulVec (d i))∈(K∙k)⊔(K∙(T.W i.val).mulVec a):=by
    apply station_response_plane_of_station_native a s k ha b d (fun i=>(hbd i).1) hrecip
    intro r hr
    apply two_extra_station_native h a s k ha hs G (activeSlice T (Matrix.vecMulVec a s)) rfl h3 hsub e f hef heJ hfJ heG hfG hcover hind
    intro r' hr' i hi
    exact rulingWord_retained_zero T eta G hB a k wf wg b0 hR (unitVec (axes q)) r' hr' i hi
    exact hr
  refine ⟨w,hw,?_⟩
  apply c.binary_response_station_roots heta G hB w axes k a s
    (by intro p;simp [k,unitVec,Pi.single_apply,haxes p]) h3 d hdir hpair hp

theorem RegularResponseRows.fixed_I5_rank_one_eval_ruling_general
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y) (heta:eta≠0)
    (G:Finset I) (hG:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (a s:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (e f:I) (hef:e≠f)
    (heJ:e∉activeSlice T (Matrix.vecMulVec a s)) (hfJ:f∉activeSlice T (Matrix.vecMulVec a s))
    (heG:e∉G) (hfG:f∉G)
    (hcover:∀ i∉G,i≠e→i≠f→i∈activeSlice T (Matrix.vecMulVec a s))
    (hind:LinearIndependent K ![(pointBank a).mkQ (T.U e),(pointBank a).mkQ (T.U f)])
    (axes:Fin 2→Fin 3) (j:Fin 3) (haxes:∀ p,axes p≠j)
    (hcoverAxes:∀ p:Fin 3,p=j∨∃ i,axes i=p)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec j) wf).val=Matrix.vecMulVec (unitVec j) c.f)
    (hg:(PartialRep T eta G hB (unitVec j) wg).val=Matrix.vecMulVec (unitVec j) c.g)
    (hIgen:InactiveColumnGeneric T.V eta) (hVnz:∀ i,T.V i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hL:Module.finrank K (((partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg)).map (projectedPairEval a))≤1):
    ∃ w:partialSecondConductor T eta G,w≠0∧∀ theta,(binaryResponseAt T eta G hB w axes theta).det=0:=by
  let k:=unitVec (K:=K) j
  obtain ⟨b0,hb0,hR⟩:=projected_eval_rank_one_right_ruling_general T eta a G axes j hcoverAxes wf wg hL
  let w:=rulingWord T eta G wf wg b0
  have hw:w≠0:=c.rulingWord_nonzero G hB k (unitVec_nonzero j) wf wg hf hg b0 hb0
  obtain ⟨b,d,hbd,hrecip⟩:=rankOne_support3_reciprocal h a s ha hs (by simp) h3
  obtain ⟨hdir,hpair⟩:=c.station_projective_directions heta hIgen a s hs b d (fun i=>(hbd i).2) hrecip
  have hp (i:(activeSlice T (Matrix.vecMulVec a s))) (q:Fin 2):
      ((PartialRep T eta G hB (unitVec (axes q)) w).val.mulVec (d i))∈(K∙k)⊔(K∙(T.W i.val).mulVec a):=by
    apply station_response_plane_of_station_native a s k ha b d (fun i=>(hbd i).1) hrecip
    intro r hr
    apply two_extra_station_native h a s k ha hs G (activeSlice T (Matrix.vecMulVec a s)) rfl h3 hsub e f hef heJ hfJ heG hfG hcover hind
    intro r' hr' i hi
    exact rulingWord_retained_zero T eta G hB a k wf wg b0 hR (unitVec (axes q)) r' hr' i hi
    exact hr
  refine ⟨w,hw,?_⟩
  apply c.binary_response_station_roots heta G hB w axes k a s
    (by intro p;simp [k,unitVec,Pi.single_apply,haxes p]) h3 d hdir hpair hp

#print axioms RegularResponseRows.fixed_I5_rank_one_eval_ruling
#print axioms RegularResponseRows.fixed_I5_rank_one_eval_ruling_general
end M3Atoms
