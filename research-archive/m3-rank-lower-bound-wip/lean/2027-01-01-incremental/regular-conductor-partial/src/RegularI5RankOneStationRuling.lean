import RegularQ5L4Terminal
import RegularI5JSelect
import RegularI5Q5RankThree
import RegularI5StationOnly
import RegularI5RankOneQuotient
import RegularSemiBinaryTerminal
/-! An opposite actual atom through both extras places their literal
W rows in the station-annihilating ray. Thus every station-column
test vanishes on the extras. Use the existing reciprocal station
determinant and the semisimple common-image exclusion. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem gamma_zero_of_W_transpose_pointbank
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (a r w:Fin 3→K)
    (hra:dotProduct w a=0) (i:I) (hW:(T.W i).transpose∈pointBank w):
    T.gamma (Matrix.vecMulVec a r) i=0:=by
  obtain ⟨v,hv⟩:=pointBank_outer_exists w (T.W i).transpose hW
  have he:T.W i=Matrix.vecMulVec v w:=by
    ext p q
    simpa [Matrix.vecMulVec_apply,mul_comm] using congrFun (congrFun hv q) p
  change Matrix.trace (Matrix.vecMulVec a r*T.W i)=0
  rw [Matrix.trace_mul_comm]
  change tracePairLin (T.W i) (Matrix.vecMulVec a r)=0
  rw [tracePairLin_outer,←Matrix.dotProduct_mulVec,he,Matrix.vecMulVec_mulVec,hra,op_smul_eq_smul,zero_smul,dotProduct_zero]

theorem station_only_response_of_extra_gamma_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (a s k:Fin 3→K) (G:Finset I) (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (B:Matrix (Fin 3) (Fin 3) K)
    (hGroup:∀ r:Fin 3→K,dotProduct r k=0→∀ i∈G,T.gamma (Matrix.vecMulVec a r) i*T.beta B i=0)
    (hExtra:∀ i∈Gᶜ\activeSlice T (Matrix.vecMulVec a s),∀ r:Fin 3→K,T.gamma (Matrix.vecMulVec a r) i=0)
    (r:Fin 3→K) (hr:dotProduct r k=0):
    (∑ i:(activeSlice T (Matrix.vecMulVec a s)),(T.gamma (Matrix.vecMulVec a r) i.val*T.beta B i.val)•T.U i.val)=Matrix.vecMulVec a r*B:=by
  classical
  have hh:=h.mul_cycleCB (Matrix.vecMulVec a r) B
  simp_rw [mul_comm (T.beta B _) (T.gamma (Matrix.vecMulVec a r) _)] at hh
  rw [←Finset.sum_subset (Finset.subset_univ (activeSlice T (Matrix.vecMulVec a s))) (fun i _ hi=>by
    by_cases hI:i∈G
    · rw [hGroup r hr i hI,zero_smul]
    · rw [hExtra i (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hI,hi⟩) r,zero_mul,zero_smul]),
    Finset.sum_subtype (activeSlice T (Matrix.vecMulVec a s)) (fun _=>Iff.rfl)] at hh
  exact hh

theorem RegularResponseRows.semi_I5_rank_one_quotient_q5_terminal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit) (heta:eta≠0)
    (he:Module.finrank K (T.conductorE eta)=4) (hI:Fintype.card I≤21)
    (G:Finset I) (hG:Gᶜ.card=5) (hg16:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (a s r:Fin 3→K) (ha:a≠0) (hs:s≠0) (ha2:a 2=0) (hr:dotProduct r eta≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hcap:EvalPointCapacity T eta) (hplane:EvalPlaneCapacity T eta)
    (hquot:TwoTransverseQuotientRows T eta a G)
    (hrow:∀ p,dotProduct p a=0→∀ i∉G,Matrix.vecMul p (T.U i)∈K∙r)
    (hshare:∀ (v r:Fin 3→K),dotProduct r a=0→
       ∀ (i j:I),i∈Gᶜ\activeSlice T (Matrix.vecMulVec a s)→j∈Gᶜ\activeSlice T (Matrix.vecMulVec a s)→
       (T.alpha (Matrix.vecMulVec v r) i=0↔T.alpha (Matrix.vecMulVec v r) j=0))
    (wf:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 2) w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec 2)=0)
    (hgen:FixedResponderMomentGeneric T eta a (unitVec 2)) (hm:∀ i∈G,T.maskLin eta (unitVec 2) i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•restrictedSecondWord T eta G z)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=5)
    (hIgen:InactiveColumnGeneric T.V eta) (hpair:BetaLiteralPairOnEta T eta) (hVnz:∀ i,T.V i≠0)
    (hCross:FixedCrossRankGeneric T eta a (unitVec 2))
    (hM:Function.Injective ((supportRestrict G).comp (T.maskLin eta)))
    (hInj:∀ w:partialSecondConductor T eta G,w≠0→Function.Injective (PartialRepInU T eta G hB w)):False:=by
  classical
  let k:=unitVec (K:=K) 2
  let wg:=restrictedSecondWord T eta G z
  have hk:k≠0:=unitVec_nonzero 2
  have hg:=c.semi_original_special_point G hB
  have hc:=partialCompatModulo_of_single_quotient_row h eta a r G hB hr hrow
  obtain ⟨hNZ,b0,hb0,hR0⟩:=c.q5_I5_rank_three_and_ruling heta hI G hG hg16 hB a s k ha hs hk
    h3 hsub hcap hplane hquot wf wg hf hg hzero hV hgen hm hframe hq hl hIgen hpair hVnz hCross hM
  have hL:=two_quotient_I5_q5_rank_le_three h eta a k G hg16 hB hquot wf wg hzero hm hM hl
  have hL3:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))=3:=by
    by_contra hn
    exact c.q5_I5_projected_rank_le_two_impossible heta G hI hG hB a s k k ha hs hk h3 hsub hcap wf wg hf hg hzero hV hgen hm hframe hq hIgen hpair hVnz (by omega)
  obtain ⟨hspan,hker⟩:=two_quotient_I5_q5_exact_span h eta a k G hg16 hB hquot wf wg hzero hm hM hl hL3
  obtain ⟨R,hu,hv⟩:=c.semi_common_row_relation heta he G hB a ha2 hc wf hf hInj hq
  have hTrue(theta:Fin 3→K)(hf0:dotProduct c.f theta=0)(hg1:dotProduct c.g theta=1):
      (PartialRep T eta G hB k wg).val.mulVec theta=k:=by rw [hg,Matrix.vecMulVec_mulVec,hg1,op_smul_eq_smul,one_smul]
  obtain ⟨hJnon,hJplane⟩:=c.rank_one_quotient_common_zero a k r k ha hk hr G hB wf wg R hframe hrow hTrue hker hm hzero hM
  let J:=commonZeroLabels T eta G R.u R.v
  have hJG:J⊆G:=Finset.filter_subset _ _
  have hJle:J.card≤3:=commonZeroLabels_eval_ray T eta R.u R.v k R.hu R.hv G hm hcap
  have hAlpha:=retainedAlpha_injective_of_omitted_V_kernel h G k hk hV
  have hAxes:∀ j:Fin 2,semiAxes j≠2:=by intro j;fin_cases j <;> decide
  have hCover:∀ p:Fin 3,p=2∨∃ i:Fin 2,semiAxes i=p:=by intro p;fin_cases p;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩;exact Or.inl rfl
  obtain ⟨hDim,hDker,hDinj⟩:=c.literal_D7_exact_kernel G hg16 hB semiAxes 2 hAxes hCover wf wg hf hg hm hframe hV hAlpha hspan
  have haxes:∀ j,k (semiAxes j)=0:=by intro j;simp [k,unitVec,Pi.single_apply,hAxes j]
  obtain ⟨r',hr',hra,hW⟩:=I5_common_zero_selects_both_extras h hI c G J hG hJG hJle hJnon a s k ha hs hk h3 hsub
    semiAxes haxes hV hDker hAlpha hDinj hJplane hshare
  let w:=rulingWord T eta G wf wg b0
  have hw:w≠0:=c.rulingWord_nonzero G hB k hk wf wg hf hg b0 hb0
  obtain ⟨b,d,hbd,hrecip⟩:=rankOne_support3_reciprocal h a s ha hs (by simp) h3
  obtain ⟨hdir,hpair'⟩:=c.station_projective_directions heta hIgen a s hs b d (fun i=>(hbd i).2) hrecip
  have hp (i:(activeSlice T (Matrix.vecMulVec a s))) (q:Fin 2):
      ((PartialRep T eta G hB (unitVec (semiAxes q)) w).val.mulVec (d i))∈(K∙k)⊔(K∙(T.W i.val).mulVec a):=by
    apply station_response_plane_of_station_native a s k ha b d (fun j=>(hbd j).1) hrecip
    intro r'' hr''
    exact station_only_response_of_extra_gamma_zero h a s k G hsub _
      (fun p hp i hi=>rulingWord_retained_zero T eta G hB a k wf wg b0 hR0 (unitVec (semiAxes q)) p hp i hi)
      (fun i hi p=>gamma_zero_of_W_transpose_pointbank T a p r' hra i (hW i hi)) r'' hr''
  have hdet:=c.binary_response_station_roots heta G hB w semiAxes k a s haxes h3 d hdir hpair' hp
  exact c.semi_binary_response_impossible heta he G hB w (hInj w hw) a ha ha2 hc hdet

#print axioms RegularResponseRows.semi_I5_rank_one_quotient_q5_terminal
end M3Atoms
