import RegularLawConicAlgebra
import RegularJAtomCommonRow
/-! Native extra moment after selecting the opposite tester. Replace
its inner direction by v−lambda eta, which is exactly a scalar of the
old extra moment direction (two independent annihilating rows). -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem special_extra_moment_rescale
    (eta f g rExtra theta v:Fin 3→K)
    (hf0:dotProduct f eta=0) (hg0:dotProduct g eta=0) (hf:f≠0)
    (hrEta:dotProduct rExtra eta≠0) (hrv:dotProduct rExtra v≠0) (hfv:dotProduct f v=0)
    (hThetaF:dotProduct f theta=0) (hThetaG:dotProduct g theta=1) (hThetaR:dotProduct rExtra theta=0):
    let lambda:=dotProduct rExtra v/dotProduct rExtra eta
    lambda≠0 ∧ v-lambda•eta=(dotProduct g v)•theta:=by
  dsimp
  let lambda:=dotProduct rExtra v/dotProduct rExtra eta
  let w:=v-lambda•eta
  have hR:rExtra∉K∙f:=by
    intro he
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp he
    apply hrEta
    rw [←hc,smul_dotProduct,hf0,smul_zero]
  have hT:theta≠0:=by intro he;rw [he,dotProduct_zero] at hThetaG;exact zero_ne_one hThetaG
  have hFw:dotProduct f w=0:=by simp [w,dotProduct_sub,dotProduct_smul,hfv,hf0]
  have hRw:dotProduct rExtra w=0:=by
    simp only [w,dotProduct_sub,dotProduct_smul,smul_eq_mul,lambda]
    rw [div_mul_cancel₀ _ hrEta,sub_self]
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (two_annihilator_ray_given f rExtra theta hf hR hT hThetaF hThetaR w hFw hRw)
  have he:=congrArg (dotProduct g) hc
  rw [dotProduct_smul,hThetaG,smul_eq_mul,mul_one] at he
  simp [w,dotProduct_sub,dotProduct_smul,hg0] at he
  exact ⟨div_ne_zero hrv hrEta,by rw [←he];exact hc.symm⟩

theorem special_J_selected_moment_terminal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I=21)
    (eta a s k f g rExtra theta:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0) (hf:f≠0)
    (hfEta:dotProduct f eta=0) (hgEta:dotProduct g eta=0) (hrEta:dotProduct rExtra eta≠0)
    (hThetaF:dotProduct f theta=0) (hThetaG:dotProduct g theta=1) (hThetaR:dotProduct rExtra theta=0)
    (G J0:Finset I) (hG:G.card=17) (hJ0:J0.card=3) (hsub:J0⊆Gᶜ) (hset:activeSlice T (Matrix.vecMulVec a s)=J0)
    (e:I) (heG:e∉G) (he0:e∉J0) (hcover:∀ i∉G,i≠e→i∈J0)
    (hB:Function.Injective (partialBetaLin T G)) (other original:partialSecondConductor T eta G)
    (R:RegularCommonRowRelation T eta G hB other original f)
    (L:(dotLin a).ker→ₗ[K](Fin 3→K))
    (hL:∀ p:(dotLin a).ker,∀ i:G,T.maskLin eta R.u i.val*T.alpha (Matrix.vecMulVec theta p.val) i.val=
        T.maskLin eta k i.val*T.maskLin eta (L p) i.val)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hrow:∀ p,dotProduct p a=0→∀ i∉G,Matrix.vecMul p (T.U i)∈K∙rExtra)
    (hka:dotProduct k a=0) (hkO:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hcap:EvalPlaneCapacity T eta) (hdir:MMRank.MatrixDirectionGeneric T.U eta) (hn:∀ i,(T.U i).mulVec eta≠0)
    (J:Finset I) (hJ:commonZeroLabels T eta G R.u R.v=J) (hJ3:J.card=3)
    (v r:Fin 3→K) (hv:v≠0) (hr:r≠0) (hra:dotProduct r a=0)
    (hS3:(activeSlice T.rotate (Matrix.vecMulVec v r)).card=3)
    (hS:activeSlice T.rotate (Matrix.vecMulVec v r)⊆insert e J) (hSe:e∈activeSlice T.rotate (Matrix.vecMulVec v r))
    (hLaw:PairQuotientGeneric eta (retainedRowProbe T (G\J) k) (retainedRowProbe T (G\J) r) (retainedRowProbe T (G\J) k v)):False:=by
  classical
  have hJG:J⊆G:=by rw [←hJ];exact Finset.filter_subset _ _
  have hrv:dotProduct rExtra v≠0:=selected_opposite_atom_quotient_nonzero T v r rExtra e (hrow r hra e heG) hSe
  have hfv:=selected_opposite_atom_common_row_zero h eta a k f G J hJG hB other original R hJ v r hr e heG hS
  let lambda:=dotProduct rExtra v/dotProduct rExtra eta
  let mu:=dotProduct g v
  have ⟨hlambda,hTheta⟩:=special_extra_moment_rescale eta f g rExtra theta v hfEta hgEta hf hrEta hrv hfv hThetaF hThetaG hThetaR
  change lambda≠0 at hlambda
  change v-lambda•eta=mu•theta at hTheta
  let L':(dotLin a).ker→ₗ[K](Fin 3→K):=mu•L
  have hL' (p:(dotLin a).ker)(i:G):T.maskLin eta R.u i.val*dotProduct p.val ((T.U i.val).mulVec (v-lambda•eta))=
      T.maskLin eta k i.val*T.maskLin eta (L' p) i.val:=by
    rw [Matrix.dotProduct_mulVec,hTheta,dotProduct_smul,smul_eq_mul,←alpha_outer_eval]
    change T.maskLin eta R.u i.val*(mu*T.alpha (Matrix.vecMulVec theta p.val) i.val)=T.maskLin eta k i.val*T.maskLin eta (mu•L p) i.val
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    linear_combination mu*(hL p i)
  let m:=(-lambda⁻¹)•L' ⟨r,by change dotProduct a r=0;rwa [dotProduct_comm]⟩
  let n:=L' ⟨k,by change dotProduct a k=0;rwa [dotProduct_comm]⟩+lambda•R.u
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
  have hLK(p:(dotLin a).ker):dotProduct (L' p) aK=0:=by
    have hh:=hL' p ⟨j,hJG hj⟩
    rw [(hJzero j hj).1,zero_mul] at hh
    rw [←T.maskLin_dot]
    exact (mul_eq_zero.mp hh.symm).resolve_left (hm j (hJG hj))
  have hmK:dotProduct m aK=0:=by simp [m,smul_dotProduct,hLK]
  have hnK:dotProduct n aK=0:=by simp [n,add_dotProduct,smul_dotProduct,hLK,huK]
  have hJpoint:∀ i∈J,(T.U i).mulVec eta∈K∙aK:=by
    intro i hi
    exact two_annihilator_ray_given R.u R.v aK R.hu R.hv haK huK hvK _ (by rw [←T.maskLin_dot];exact (hJzero i hi).1) (by rw [←T.maskLin_dot];exact (hJzero i hi).2)
  have hJlit:=generic_eval_three_literal_point h hi.le eta aK haK hdir hn J hJ3 hJpoint
  have hFull:∀ i∈G,(T.U i).mulVec eta∈K∙aK→i∈J:=by
    intro i hi hp
    rw [←hJ]
    exact Finset.mem_filter.mpr ⟨hi,by rw [T.maskLin_dot];exact vector_in_ray_annihilated R.u aK _ huK hp,by rw [T.maskLin_dot];exact vector_in_ray_annihilated R.v aK _ hvK hp⟩
  have h1(i:I)(hi:i∈G):dotProduct R.u ((T.U i).mulVec eta)*dotProduct r ((T.U i).mulVec eta)=dotProduct k ((T.U i).mulVec eta)*dotProduct m ((T.U i).mulVec eta):=by
    have hh:=hL' ⟨r,by change dotProduct a r=0;rwa [dotProduct_comm]⟩ ⟨i,hi⟩
    rw [T.maskLin_dot,T.maskLin_dot,T.maskLin_dot,Matrix.mulVec_sub,Matrix.mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul] at hh
    by_cases hj':i∈J
    · have hu0:= (hJzero i hj').1
      rw [T.maskLin_dot] at hu0
      rw [hu0,zero_mul] at hh ⊢
      change 0=dotProduct k ((T.U i).mulVec eta)*dotProduct ((-lambda⁻¹)•L' ⟨r,_⟩) ((T.U i).mulVec eta)
      rw [smul_dotProduct,smul_eq_mul]
      have he:=congrArg (fun x:K=>(-lambda⁻¹)*x) hh
      linear_combination he
    · have hQ:=congrFun hQv i
      change (if i∈G\J then dotProduct r ((T.U i).mulVec v) else 0)=0 at hQ
      rw [if_pos (Finset.mem_sdiff.mpr ⟨hi,hj'⟩)] at hQ
      rw [hQ,zero_sub] at hh
      change _=dotProduct k ((T.U i).mulVec eta)*dotProduct ((-lambda⁻¹)•L' ⟨r,_⟩) ((T.U i).mulVec eta)
      rw [smul_dotProduct,smul_eq_mul]
      have he:=congrArg (fun x:K=>(-lambda⁻¹)*x) hh
      calc
        dotProduct R.u ((T.U i).mulVec eta)*dotProduct r ((T.U i).mulVec eta)=(-lambda⁻¹)*(dotProduct R.u ((T.U i).mulVec eta)*(-(lambda*dotProduct r ((T.U i).mulVec eta)))):=by
          field_simp [hlambda] <;> ring
        _ = _ := by rw [he];ring
  have h2(i:I)(hi:i∈G\J):dotProduct R.u ((T.U i).mulVec eta)*dotProduct k ((T.U i).mulVec v)=dotProduct k ((T.U i).mulVec eta)*dotProduct n ((T.U i).mulVec eta):=by
    have hh:=hL' ⟨k,by change dotProduct a k=0;rwa [dotProduct_comm]⟩ ⟨i,(Finset.mem_sdiff.mp hi).1⟩
    rw [T.maskLin_dot,T.maskLin_dot,T.maskLin_dot,Matrix.mulVec_sub,Matrix.mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul] at hh
    change _=dotProduct k ((T.U i).mulVec eta)*dotProduct (L' ⟨k,_⟩+lambda•R.u) ((T.U i).mulVec eta)
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    linear_combination hh
  have hrk:r∉K∙k:=by
    intro hm
    obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hm
    have hh:Matrix.vecMul r (T.U e)=0:=by rw [←hb,Matrix.smul_vecMul,hkO e heG,smul_zero]
    exact (Finset.mem_filter.mp hSe).2 (by change T.alpha (Matrix.vecMulVec v r) e=0;rw [alpha_outer_eval,hh,zero_dotProduct])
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
  exact special_J_row_mn_algebra h hi.le eta a aK k r v R.u m n ha haK hk hrk hv R.hu hka hra hkK huK hmK hnK
    G J0 J hG hJ0 hJ3 hJG hdis e hcover' hOld hJlit hFull hcap (fun i hi=>by rw [←T.maskLin_dot];exact hm i hi) hQv hLaw h1 h2

#print axioms special_J_selected_moment_terminal
end M3Atoms
