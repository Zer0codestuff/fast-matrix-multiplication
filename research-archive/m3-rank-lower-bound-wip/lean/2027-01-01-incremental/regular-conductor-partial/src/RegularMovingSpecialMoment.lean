import RegularMovingLawAlgebra
import RegularGeneralCommonZero
import RegularMovingLawGauge
import RegularJAtomCommonRow
/-! After selection of the opposite atom v⊗r, use v as the
corrected test's inner column and r as correction pivot. The final
m,n relations now use a fixed complement p of r, not the moving k. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem moving_J_selected_moment_terminal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I=21)
    (eta a s k f:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0)
    (G J0:Finset I) (hG:G.card=17) (hJ0:J0.card=3) (hsub:J0⊆Gᶜ) (hset:activeSlice T (Matrix.vecMulVec a s)=J0)
    (e:I) (heG:e∉G) (he0:e∉J0) (hcover:∀ i∉G,i≠e→i∈J0)
    (hB:Function.Injective (partialBetaLin T G)) (other original:partialSecondConductor T eta G)
    (R:RegularCommonRowRelation T eta G hB other original f)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•other+y•original)
    (hker:(partialSecondSpanMap T eta G).ker=(retainedMomentMap T eta k G).range)
    (hM:Function.Injective ((supportRestrict G).comp (T.maskLin eta)))
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hka:dotProduct k a=0) (hke:dotProduct k ((T.U e).mulVec eta)=0)
    (hcap:EvalPlaneCapacity T eta) (hdir:MMRank.MatrixDirectionGeneric T.U eta) (hn:∀ i,(T.U i).mulVec eta≠0)
    (J:Finset I) (hJ:commonZeroLabels T eta G R.u R.v=J) (hJ3:J.card=3)
    (v r:Fin 3→K) (hv:v≠0) (hr:r≠0) (hra:dotProduct r a=0)
    (hS3:(activeSlice T.rotate (Matrix.vecMulVec v r)).card=3)
    (hS:activeSlice T.rotate (Matrix.vecMulVec v r)⊆insert e J) (hSe:e∈activeSlice T.rotate (Matrix.vecMulVec v r))
    (hLaw:MovingI4LawOnChart T eta a s):False:=by
  classical
  have hJG:J⊆G:=by rw [←hJ];exact Finset.filter_subset _ _
  have hfv:=selected_opposite_atom_common_row_zero h eta a k f G J hJG hB other original R hJ v r hr e heG hS
  have hrv:dotProduct r ((T.U e).mulVec v)≠0:=by
    have hh: T.alpha (Matrix.vecMulVec v r) e≠0:=(Finset.mem_filter.mp hSe).2
    rwa [alpha_outer_eval,←Matrix.dotProduct_mulVec] at hh
  have hrL:Matrix.vecMul r (T.U e)≠0:=by
    intro hz
    apply hrv
    rw [Matrix.dotProduct_mulVec,hz,zero_dotProduct]
  obtain ⟨hrow,p,hpa,hpr,hgen⟩:=hLaw v r hv hr hS3
  have hrEta:=hrow e hrL
  have hrk:r∉K∙k:=by
    intro he
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp he
    exact hrEta (by rw [←hc,smul_dotProduct,hke,smul_zero])
  have hp:p≠0:=fun he=>hpr (by rw [he];exact Submodule.zero_mem _)
  have hrp:r∉K∙p:=nonprop_symmetric p r hp hr hpr
  let A:=(extraCorrectedTest (T.U e) eta v r).domRestrict ((dotLin a).ker)
  have hA(b:(dotLin a).ker)(i:I)(hi:i∉G):T.alpha (A b) i=0:=
    extraCorrectedTest_alpha_zero h eta a r s v ha hs hra G e heG hrEta (hset.symm ▸ hJ0) (fun j hj hje=>hset.symm ▸ hcover j hj hje) b i hi
  have hResp(b:(dotLin a).ker)(w:partialSecondConductor T eta G):(PartialRep T eta G hB R.u w).val*A b=0:=by
    change (PartialRep T eta G hB R.u w).val*extraCorrectedTest (T.U e) eta v r b.val=_
    rw [extraCorrectedTest_mul _ _ _ _ _ _ (partialRep_input_zero T eta G hB R.u w),
      common_row_relation_input_zero T eta G hB other original f v R hfv hframe w,Matrix.zero_vecMulVec]
  obtain ⟨L,hL⟩:=exact_extra_moment_general h eta a k G hB R.u A hA hResp hker hm hM
  let r':(dotLin a).ker:=⟨r,by change dotProduct a r=0;rwa [dotProduct_comm]⟩
  let p':(dotLin a).ker:=⟨p,by change dotProduct a p=0;rwa [dotProduct_comm]⟩
  let lam:=dotProduct r ((T.U e).mulVec v)/dotProduct r ((T.U e).mulVec eta)
  let c:=dotProduct p ((T.U e).mulVec v)/dotProduct r ((T.U e).mulVec eta)
  have hlam:lam≠0:=div_ne_zero hrv hrEta
  let m:=(-lam⁻¹)•L r'
  let n:=L p'+c•m
  have hL' (b:(dotLin a).ker)(i:G):
      dotProduct R.u ((T.U i.val).mulVec eta)*
      (dotProduct b.val ((T.U i.val).mulVec v)-
        (dotProduct b.val ((T.U e).mulVec v)/dotProduct r ((T.U e).mulVec eta))*dotProduct r ((T.U i.val).mulVec eta))=
       dotProduct k ((T.U i.val).mulVec eta)*dotProduct (L b) ((T.U i.val).mulVec eta):=by
    have hh:=hL b i
    change T.maskLin eta R.u i.val*T.alphaLin
      (Matrix.vecMulVec v b.val-(dotProduct b.val ((T.U e).mulVec v)/dotProduct r ((T.U e).mulVec eta))•Matrix.vecMulVec eta r) i.val=_ at hh
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,MatrixTape.alphaLin_apply,MatrixTape.alphaLin_apply,smul_eq_mul] at hh
    simpa only [T.maskLin_dot,alpha_outer_eval,←Matrix.dotProduct_mulVec] using hh
  have hQv:retainedRowProbe T (G\J) r v=0:=by
    funext i
    by_cases hI:i∈G\J
    · have hnot:i∉activeSlice T.rotate (Matrix.vecMulVec v r):=fun he=>by
        rcases Finset.mem_insert.mp (hS he) with rfl|hj
        · exact heG (Finset.mem_sdiff.mp hI).1
        · exact (Finset.mem_sdiff.mp hI).2 hj
      have he:T.alpha (Matrix.vecMulVec v r) i=0:=by
        by_contra hn'
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn'⟩)
      rw [alpha_outer_eval,←Matrix.dotProduct_mulVec] at he
      change (if i∈G\J then dotProduct r ((T.U i).mulVec v) else 0)=0
      rw [if_pos hI,he]
    · change (if i∈G\J then dotProduct r ((T.U i).mulVec v) else 0)=0
      rw [if_neg hI]
  obtain ⟨j,hj⟩:J.Nonempty:=Finset.card_pos.mp (by omega)
  let aK:=(T.U j).mulVec eta
  have haK:aK≠0:=hn j
  have hkK:dotProduct k aK≠0:=by rw [←T.maskLin_dot];exact hm j (hJG hj)
  have hJzero(i:I)(hi:i∈J):T.maskLin eta R.u i=0∧T.maskLin eta R.v i=0:=by rw [←hJ] at hi;exact (Finset.mem_filter.mp hi).2
  have huK:dotProduct R.u aK=0:=by rw [←T.maskLin_dot];exact (hJzero j hj).1
  have hvK:dotProduct R.v aK=0:=by rw [←T.maskLin_dot];exact (hJzero j hj).2
  have hLK(b:(dotLin a).ker):dotProduct (L b) aK=0:=by
    have hh:=hL b ⟨j,hJG hj⟩
    rw [(hJzero j hj).1,zero_mul] at hh
    rw [←T.maskLin_dot]
    exact (mul_eq_zero.mp hh.symm).resolve_left (hm j (hJG hj))
  have hmK:dotProduct m aK=0:=by simp [m,smul_dotProduct,hLK]
  have hnK:dotProduct n aK=0:=by simp [n,add_dotProduct,smul_dotProduct,hLK,hmK]
  have hJpoint:∀ i∈J,(T.U i).mulVec eta∈K∙aK:=by
    intro i hi
    exact two_annihilator_ray_given R.u R.v aK R.hu R.hv haK huK hvK _ (by rw [←T.maskLin_dot];exact (hJzero i hi).1) (by rw [←T.maskLin_dot];exact (hJzero i hi).2)
  have hJlit:=generic_eval_three_literal_point h hi.le eta aK haK hdir hn J hJ3 hJpoint
  have hFull:∀ i∈G,(T.U i).mulVec eta∈K∙aK→i∈J:=by
    intro i hi hp
    rw [←hJ]
    exact Finset.mem_filter.mpr ⟨hi,by rw [T.maskLin_dot];exact vector_in_ray_annihilated R.u aK _ huK hp,by rw [T.maskLin_dot];exact vector_in_ray_annihilated R.v aK _ hvK hp⟩
  have h1(i:I)(hi:i∈G):dotProduct R.u ((T.U i).mulVec eta)*dotProduct r ((T.U i).mulVec eta)=dotProduct k ((T.U i).mulVec eta)*dotProduct m ((T.U i).mulVec eta):=by
    have hh:=hL' r' ⟨i,hi⟩
    change dotProduct R.u ((T.U i).mulVec eta)*(dotProduct r ((T.U i).mulVec v)-lam*dotProduct r ((T.U i).mulVec eta))=_ at hh
    change _=dotProduct k ((T.U i).mulVec eta)*dotProduct ((-lam⁻¹)•L r') ((T.U i).mulVec eta)
    rw [smul_dotProduct,smul_eq_mul]
    by_cases hj':i∈J
    · have hu0:= (hJzero i hj').1
      rw [T.maskLin_dot] at hu0
      rw [hu0,zero_mul] at hh ⊢
      linear_combination (-lam⁻¹)*hh
    · have hQ:=congrFun hQv i
      change (if i∈G\J then dotProduct r ((T.U i).mulVec v) else 0)=0 at hQ
      rw [if_pos (Finset.mem_sdiff.mpr ⟨hi,hj'⟩)] at hQ
      rw [hQ,zero_sub] at hh
      have he:=congrArg (fun x:K=>(-lam⁻¹)*x) hh
      calc
        dotProduct R.u ((T.U i).mulVec eta)*dotProduct r ((T.U i).mulVec eta)=(-lam⁻¹)*(dotProduct R.u ((T.U i).mulVec eta)*(-(lam*dotProduct r ((T.U i).mulVec eta)))):=by
          field_simp [hlam] <;> ring
        _ = _ := by rw [he];ring
  have h2(i:I)(hi:i∈G\J):dotProduct R.u ((T.U i).mulVec eta)*dotProduct p ((T.U i).mulVec v)=dotProduct k ((T.U i).mulVec eta)*dotProduct n ((T.U i).mulVec eta):=by
    have hh:=hL' p' ⟨i,(Finset.mem_sdiff.mp hi).1⟩
    change dotProduct R.u ((T.U i).mulVec eta)*(dotProduct p ((T.U i).mulVec v)-c*dotProduct r ((T.U i).mulVec eta))=_ at hh
    change _=dotProduct k ((T.U i).mulVec eta)*dotProduct (L p'+c•m) ((T.U i).mulVec eta)
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    linear_combination hh+c*(h1 i (Finset.mem_sdiff.mp hi).1)
  have hK:k∈K∙p⊔K∙r:=by
    rw [pair_span_eq_ann p r a hp hrp ha hpa hra]
    change dotProduct a k=0
    rwa [dotProduct_comm]
  obtain ⟨x,hx,y,hy,heq⟩:=Submodule.mem_sup.mp hK
  obtain ⟨alpha,hα⟩:=Submodule.mem_span_singleton.mp hx
  obtain ⟨beta,hβ⟩:=Submodule.mem_span_singleton.mp hy
  have hkp:k=alpha•p+beta•r:=by rw [hα,hβ,heq]
  have halpha:alpha≠0:=by
    intro hz
    rw [hz,zero_smul,zero_add] at hkp
    have hh:=congrArg (fun w=>dotProduct w ((T.U e).mulVec eta)) hkp
    rw [hke,smul_dotProduct,smul_eq_mul] at hh
    have hβ0:beta=0:=(mul_eq_zero.mp hh.symm).resolve_right hrEta
    rw [hβ0,zero_smul] at hkp
    exact hk hkp
  have hOld:∀ i∈J0,T.U i∈pointBank a:=by
    intro i hi
    have hh:=rankOne_support3_bank h a s ha hs (by simp) (hset.symm ▸ hJ0)
    exact hh ▸ activeU_mem T _ i (hset.symm ▸ hi)
  have hcover':∀ i:I,i≠e→i∈G\J∨i∈J0∨i∈J:=by
    intro i hi
    by_cases hI:i∈G
    · by_cases hJ':i∈J
      · exact Or.inr (Or.inr hJ')
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hI,hJ'⟩)
    · exact Or.inr (Or.inl (hcover i hI hi))
  have hdis:Disjoint G J0:=Finset.disjoint_left.mpr (fun i hi hj=>Finset.mem_compl.mp (hsub hj) hi)
  exact moving_J_row_mn_algebra h hi.le eta a aK k r p v R.u m n ha haK hk hrk hv R.hu hka hra hpa hp hrp alpha beta halpha hkp hkK huK hmK hnK
    G J0 J hG hJ0 hJ3 hJG hdis e hcover' hOld hJlit hFull hcap (fun i hi=>by rw [←T.maskLin_dot];exact hm i hi) hQv (hgen (G\J)) h1 h2

#print axioms moving_J_selected_moment_terminal
end M3Atoms
