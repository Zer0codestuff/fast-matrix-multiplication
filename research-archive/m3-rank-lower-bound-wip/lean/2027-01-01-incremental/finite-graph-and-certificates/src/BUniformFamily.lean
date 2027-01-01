import NativeFourProportional
import StrictTwoMissGeometry
import ExactPlaneSeven
import ExactPlaneEight

/- SOURCE UniformSingleton.lean -/

/-! Literal physical evaluation in a one-missed-B plane. Probe the W
column with a row vanishing on the old B column, then the W row with a
dual A coordinate. Singleton groups have no cancellation. -/
open scoped BigOperators Matrix
namespace M3PlaneFilter
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem B_probe_sum
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (B:Matrix S Q K) (L:Finset I) (hβ:∀ i∉L,T.beta B i=0)
    (a:P→K) (s:S→K) :
    (∑ i∈L,(T.beta B i*dotProduct (wRow T s i) a) • T.U i)=
      Matrix.vecMulVec a (Matrix.vecMul s B) := by
  classical
  calc
    _ = ∑ i,(T.beta B i*dotProduct (wRow T s i) a) • T.U i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hin
      rw [hβ i hin,zero_mul,zero_smul]
    _ = Matrix.vecMulVec a s * B := by rw [← h.mul_cycleCB]; simp_rw [gamma_outer_wRow]
    _ = _ := Matrix.vecMulVec_mul _ _ _

theorem single_B_probe
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (B:Matrix S Q K) (L:Finset I) (hβ:∀ i∉L,T.beta B i=0)
    (a:P→K) (s:S→K) (e:I) (he:e∈L)
    (hzero:∀ i∈L,i≠e→dotProduct (wRow T s i) a=0) :
    (T.beta B e*dotProduct (wRow T s e) a) • T.U e=
      Matrix.vecMulVec a (Matrix.vecMul s B) := by
  rw [← B_probe_sum h B L hβ a s,Finset.sum_eq_single e]
  · intro j hj hje
    rw [hzero j hj hje,mul_zero,zero_smul]
  · exact fun hn=>False.elim (hn he)

/-- In an old-missed-B plane, a singleton extra with a reciprocal
physical row coordinate yields exactly one literal U bank factor. -/
theorem singleton_B_projected_identity
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (B:Matrix S Q K) (G X:Finset I) (hβ:∀ i∉G∪X,T.beta B i=0)
    (t:S→K) (c:I→S→K) (p:I→P→K)
    (hG:∀ i∈G,T.W i∈pointBank t) (hX:∀ i∈X,T.W i=Matrix.vecMulVec (c i) (p i))
    (e:I) (he:e∈X) (a:P→K) (s:S→K) (hs:dotProduct s t=0)
    (ha:dotProduct (p e) a=1)
    (hothers:∀ i∈X,i≠e→dotProduct (p i) a=0) :
    (T.beta B e*dotProduct s (c e)) • T.U e=
      Matrix.vecMulVec a (Matrix.vecMul s B) := by
  have hh := single_B_probe h B (G∪X) hβ a s e (Finset.mem_union_right _ he)
    (by
      intro i hi hne
      rcases Finset.mem_union.mp hi with hi|hi
      · obtain ⟨v,hv⟩ := pointBank_outer_exists t (T.W i) (hG i hi)
        rw [wRow_outer T s i t v hv,hs,zero_smul,zero_dotProduct]
      · rw [wRow_outer T s i (c i) (p i) (hX i hi),smul_dotProduct,hothers i hi hne,smul_zero])
  rw [wRow_outer T s e (c e) (p e) (hX e he),smul_dotProduct,ha,smul_eq_mul,mul_one] at hh
  exact hh

theorem singleton_common_column_inactive
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (B:Matrix S Q K) (G X:Finset I) (hβ:∀ i∉G∪X,T.beta B i=0)
    (t:S→K) (c:I→S→K) (p:I→P→K)
    (hG:∀ i∈G,T.W i∈pointBank t) (hX:∀ i∈X,T.W i=Matrix.vecMulVec (c i) (p i))
    (e:I) (he:e∈X) (a:P→K) (s:S→K) (hs:dotProduct s t=0)
    (ha:dotProduct (p e) a=1)
    (hothers:∀ i∈X,i≠e→dotProduct (p i) a=0)
    (hc:dotProduct s (c e)≠0) (hU:T.U e≠0)
    (hB:Matrix.vecMul s B=0) : T.beta B e=0 := by
  have hh := singleton_B_projected_identity h B G X hβ t c p hG hX e he a s hs ha hothers
  rw [hB,Matrix.vecMulVec_zero] at hh
  exact (mul_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hU)).resolve_right hc

theorem singleton_B_rankone_active
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (B:Matrix S Q K) (G X:Finset I) (hβ:∀ i∉G∪X,T.beta B i=0)
    (t:S→K) (c:I→S→K) (p:I→P→K)
    (hG:∀ i∈G,T.W i∈pointBank t) (hX:∀ i∈X,T.W i=Matrix.vecMulVec (c i) (p i))
    (e:I) (he:e∈X) (a:P→K) (s:S→K) (hs:dotProduct s t=0)
    (ha:dotProduct (p e) a=1)
    (hothers:∀ i∈X,i≠e→dotProduct (p i) a=0)
    (b:Q→K) (hb:b≠0) (hB:Matrix.vecMul s B=b) :
    T.beta B e≠0 ∧ dotProduct s (c e)≠0 ∧
      T.U e=Matrix.vecMulVec ((T.beta B e*dotProduct s (c e))⁻¹ • a) b := by
  have hh := singleton_B_projected_identity h B G X hβ t c p hG hX e he a s hs ha hothers
  rw [hB] at hh
  have ha0:a≠0 := by intro hz; rw [hz,dotProduct_zero] at ha; exact zero_ne_one ha
  have hab:Matrix.vecMulVec a b≠0 := Matrix.vecMulVec_ne_zero ha0 hb
  have hc:T.beta B e*dotProduct s (c e)≠0 := by intro hz; rw [hz,zero_smul] at hh; exact hab hh.symm
  refine ⟨(mul_ne_zero_iff.mp hc).1,(mul_ne_zero_iff.mp hc).2,?_⟩
  have heq := congrArg (fun M:Matrix P Q K=>(T.beta B e*dotProduct s (c e))⁻¹ • M) hh
  rw [smul_smul,inv_mul_cancel₀ hc,one_smul] at heq
  rw [heq]
  ext i j
  simp [Matrix.vecMulVec_apply,mul_assoc]

#print axioms B_probe_sum
#print axioms single_B_probe
#print axioms singleton_B_projected_identity
#print axioms singleton_common_column_inactive
#print axioms singleton_B_rankone_active
end M3PlaneFilter

/- SOURCE UniformOffDiagonal.lean -/

/-! A repeated-root two-dimensional B pencil with an actual old
rank-one support-three atom cannot have at most four further labels.
Uses only one-bank contractions and ordinary Sylvester dimensions. -/
open scoped BigOperators Matrix
namespace M3PlaneFilter
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem alpha_outer_eval (T : MatrixTape K P Q S I) (q : Q→K) (p : P→K) (i : I) :
    T.alpha (Matrix.vecMulVec q p) i=dotProduct p ((T.U i).mulVec q) := by
  change T.rotate.gamma (Matrix.vecMulVec q p) i=_
  rw [gamma_outer_wRow]
  change dotProduct (p ᵥ* T.U i) q=dotProduct p ((T.U i).mulVec q)
  simp only [Matrix.vecMul,Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- The two native off-diagonal components force three independent
literal projected U and W directions with zero mixed pairing.
This needs six exterior terms, not four. -/
theorem offdiag_B_support_six
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (hp : Fintype.card P=3)
    (t₀ t₁ : S→K) (b₀ b₁ : Q→K)
    (ht₀ : t₀≠0) (hb₀ : b₀≠0)
    (ht : LinearIndependent K (![t₀,t₁] : Fin 2→S→K))
    (hb : LinearIndependent K (![b₀,b₁] : Fin 2→Q→K))
    (G : Finset I) (hG : activeSlice T.rotate.rotate (Matrix.vecMulVec t₀ b₀)=G)
    (hG3 : G.card=3) (X : Finset I)
    (hβ : ∀ i∉G∪X,
      T.beta (Matrix.vecMulVec t₀ b₁+Matrix.vecMulVec t₁ b₀) i=0) :
    6≤X.card := by
  classical
  obtain ⟨s₁,s₀,hs₁0,hs₁1,hs₀0,hs₀1⟩ := dual_pair t₀ t₁ ht
  obtain ⟨q₁,q₀,hq₁0,hq₁1,hq₀0,hq₀1⟩ := dual_pair b₀ b₁ hb
  have hq₀ : dotProduct b₀ q₀=0 := by simpa [dotProduct_comm] using hq₀0
  have hq₀' : dotProduct b₁ q₀=1 := by simpa [dotProduct_comm] using hq₀1
  have hq₁ : dotProduct b₀ q₁=1 := by simpa [dotProduct_comm] using hq₁0
  let B := Matrix.vecMulVec t₀ b₁+Matrix.vecMulVec t₁ b₀
  have hBq : B.mulVec q₀=t₀ := by
    rw [show B=Matrix.vecMulVec t₀ b₁+Matrix.vecMulVec t₁ b₀ from rfl,
      Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,hq₀,hq₀']
    simp
  have hBs : Matrix.vecMul s₀ B=b₀ := by
    rw [show B=Matrix.vecMulVec t₀ b₁+Matrix.vecMulVec t₁ b₀ from rfl,
      Matrix.vecMul_add,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec,hs₀0,hs₀1,
      zero_smul,one_smul,zero_add]
  have hGzeroU : ∀ i∈G,(T.U i).mulVec q₀=0 := by
    intro i hi
    have hh := rankOne_support3_transpose_bank h.rotate.rotate t₀ b₀ ht₀ hb₀ hp
      (hG ▸ hG3) i (hG.symm ▸ hi)
    obtain ⟨v,hv⟩ := rowBank_outer b₀ (T.U i) hh
    rw [hv,Matrix.vecMulVec_mulVec,hq₀]
    simp
  have hGzeroW : ∀ i∈G,wRow T s₀ i=0 := by
    intro i hi
    have hbank := rankOne_support3_bank h.rotate.rotate t₀ b₀ ht₀ hb₀ hp (hG ▸ hG3)
    rw [hG] at hbank
    obtain ⟨v,hv⟩ := pointBank_outer_exists t₀ (T.W i)
      (hbank ▸ activeU_mem T.rotate.rotate G i hi)
    rw [wRow_outer T s₀ i t₀ v hv,hs₀0,zero_smul]
  -- Actual coefficient code in the projected U bank.
  let f : (P→K)→ₗ[K] ({i // i∈X}→K) :=
    { toFun p i := dotProduct p ((T.U i).mulVec q₀)*T.beta B i
      map_add' p p' := by funext i; simp [add_dotProduct,add_mul]
      map_smul' c p := by funext i; simp [smul_dotProduct,smul_eq_mul,mul_assoc] }
  let g : ({i // i∈X}→K)→ₗ[K] (P→K) :=
    bankMap (fun i : {i // i∈X}=>wRow T s₀ i)
  -- Native BA contraction, restricted to the exterior factors.
  have hBA (p : P→K) (s : S→K) :
      (∑ i : {i // i∈X},f p i • wRow T s i)=dotProduct s t₀ • p := by
    have hnative := congrArg (leftApply s) (h.mul_eq (Matrix.vecMulVec q₀ p) B)
    rw [map_sum] at hnative
    simp_rw [map_smul,alpha_outer_eval,leftApply_eq_vecMul] at hnative
    rw [Matrix.mul_vecMulVec,hBq,Matrix.vecMul_vecMulVec] at hnative
    calc
      (∑ i : {i // i∈X},f p i • wRow T s i)=
          ∑ i∈X,(dotProduct p ((T.U i).mulVec q₀)*T.beta B i) • wRow T s i :=
        (Finset.sum_subtype X (fun _=>Iff.rfl)
          (fun i=>(dotProduct p ((T.U i).mulVec q₀)*T.beta B i) • wRow T s i)).symm
      _ = ∑ i,(dotProduct p ((T.U i).mulVec q₀)*T.beta B i) • wRow T s i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i hi hnot
        by_cases hiG : i∈G
        · rw [hGzeroU i hiG,dotProduct_zero,zero_mul,zero_smul]
        · have hh : i∉G∪X := fun he=>by rcases Finset.mem_union.mp he with he|he; exact hiG he; exact hnot he
          rw [hβ i hh,mul_zero,zero_smul]
      _ = _ := hnative
  have hfinj : Function.Injective f := by
    intro p q he
    have hh := hBA p s₁
    have hh' := hBA q s₁
    rw [hs₁0,one_smul] at hh hh'
    rw [he] at hh
    exact hh.symm.trans hh'
  -- The projected W bank spans the entire physical row space,
  -- since the native C(s₀)B response recovers every a.
  have hgin : ∀ a : P→K,(∀ i : {i // i∈X},dotProduct (wRow T s₀ i) a=0) → a=0 := by
    intro a ha
    have hh := h.mul_cycleCB (Matrix.vecMulVec a s₀) B
    have hnative := congrArg (rightApply q₁) hh
    rw [map_sum] at hnative
    simp_rw [map_smul,gamma_outer_wRow] at hnative
    rw [Matrix.vecMulVec_mul,hBs] at hnative
    change (∑ i,(T.beta B i*dotProduct (wRow T s₀ i) a) • rightApply q₁ (T.U i))=
      (Matrix.vecMulVec a b₀).mulVec q₁ at hnative
    rw [Matrix.vecMulVec_mulVec,hq₁] at hnative
    simp only [MulOpposite.op_one,one_smul] at hnative
    have hz : (∑ i,(T.beta B i*dotProduct (wRow T s₀ i) a) • rightApply q₁ (T.U i))=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hiX : i∈X
      · rw [ha ⟨i,hiX⟩,mul_zero,zero_smul]
      · by_cases hiG : i∈G
        · rw [hGzeroW i hiG,zero_dotProduct,mul_zero,zero_smul]
        · have hh : i∉G∪X := fun he=>by rcases Finset.mem_union.mp he with he|he; exact hiG he; exact hiX he
          rw [hβ i hh,zero_mul,zero_smul]
    exact hnative.symm.trans hz
  have hg : g.range=⊤ := by
    by_contra he
    have hlt : g.range<⊤ := lt_of_le_of_ne le_top he
    obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_lt hlt
    obtain ⟨φ,hφv,hφ⟩ := Submodule.exists_le_ker_of_notMem hv
    obtain ⟨a,ha⟩ := dotLin_surjective φ
    have hz (i : {i // i∈X}) : dotProduct (wRow T s₀ i) a=0 := by
      have he : wRow T s₀ i∈g.range := by
        rw [show g.range=(bankMap _).range from rfl,bankMap_range]
        exact Submodule.subset_span ⟨i,rfl⟩
      have hh := LinearMap.mem_ker.mp (hφ he)
      rw [← ha] at hh
      change dotProduct a (wRow T s₀ i)=0 at hh
      simpa only [dotProduct_comm] using hh
    have ha0 := hgin a hz
    rw [ha0,map_zero] at ha
    exact hφv (by rw [← ha]; rfl)
  have hcomp : g.comp f=0 := by
    apply LinearMap.ext
    intro p
    ext k
    have hh := hBA p s₀
    rw [hs₀0,zero_smul] at hh
    exact congrFun hh k
  have hf3 : Module.finrank K f.range=3 := by
    rw [← (LinearEquiv.ofInjective f hfinj).finrank_eq,Module.finrank_fintype_fun_eq_card,hp]
  have hsyl := sylvester_dim f g
  rw [hf3,hg,finrank_top,Module.finrank_fintype_fun_eq_card,hp,hcomp,
    LinearMap.range_zero,finrank_bot,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hsyl
  omega

#print axioms alpha_outer_eval
#print axioms offdiag_B_support_six
end M3PlaneFilter

/- SOURCE UniformCommonCol.lean -/

/-! Common-column alternative in the all-A-covered one-miss plane is
impossible: two singleton A probes kill two exterior labels, leaving
at most five support labels for a native two-dimensional row bank. -/
open scoped BigOperators Matrix
namespace M3PlaneFilter
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem common_column_row_mass
    (E:Submodule K (Matrix S Q K)) (t:S→K) (ht:t≠0)
    (hcol:∀ B∈E,B∈pointBank t) :
    Module.finrank K E≤Module.finrank K (rowAggregate E) := by
  classical
  obtain ⟨j,hj⟩ := M3Pointcap.exists_nonzero_coord ht
  let s:S→K := Pi.single j ((t j)⁻¹)
  have hs:dotProduct s t=1 := by simp [s,dotProduct,Pi.single_apply,hj]
  let f := (leftApply s).comp E.subtype
  have hf : Function.Injective f := by
    intro x y he
    obtain ⟨u,hu⟩ := pointBank_outer_exists t x.val (hcol x.val x.property)
    obtain ⟨v,hv⟩ := pointBank_outer_exists t y.val (hcol y.val y.property)
    change leftApply s x.val=leftApply s y.val at he
    rw [leftApply_eq_vecMul,leftApply_eq_vecMul] at he
    rw [hu,hv,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec,hs,one_smul,one_smul] at he
    apply Subtype.ext
    rw [hu,hv,he]
  have hle : f.range≤rowAggregate E := by
    rintro _ ⟨B,rfl⟩
    change leftApply s B.val∈rowAggregate E
    rw [leftApply_eq_vecMul]
    have he:rowApply s B.val=Matrix.vecMul s B.val:=by funext j;simp [rowApply,Matrix.vecMul,dotProduct,mul_comm]
    rw [←he]
    exact rowApply_mem_rowBank (colAggregate E) (rowAggregate E) B.val (test_le_doubleBank E B.property) s
  rw [(LinearEquiv.ofInjective f hf).finrank_eq]
  exact Submodule.finrank_mono hle

theorem uniform_common_column_impossible
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (hp:Fintype.card P=3) (E:Submodule K (Matrix S Q K)) (h2:Module.finrank K E=2)
    (G X:Finset I) (hG3:G.card=3) (hX4:X.card=4) (hdisj:Disjoint G X)
    (hE:supported T.rotate.rotate (G∪X) E)
    (t:S→K) (ht:t≠0) (c:I→S→K) (p:I→P→K)
    (hG:∀ i∈G,T.W i∈pointBank t) (hX:∀ i∈X,T.W i=Matrix.vecMulVec (c i) (p i))
    (e f:I) (he:e∈X) (hf:f∈X) (hef:e≠f)
    (a a':P→K) (s s':S→K) (hs:dotProduct s t=0) (hs':dotProduct s' t=0)
    (ha:dotProduct (p e) a=1) (ha':dotProduct (p f) a'=1)
    (hothers:∀ i∈X,i≠e→dotProduct (p i) a=0)
    (hothers':∀ i∈X,i≠f→dotProduct (p i) a'=0)
    (hc:dotProduct s (c e)≠0) (hc':dotProduct s' (c f)≠0)
    (hU:T.U e≠0) (hU':T.U f≠0)
    (hcol:∀ B∈E,B∈pointBank t) : False := by
  classical
  let L := G∪(X.erase e).erase f
  have hβ : supported T.rotate.rotate L E := by
    intro B hB i hi
    obtain ⟨b,hb⟩ := pointBank_outer_exists t B (hcol B hB)
    have hBs:Matrix.vecMul s B=0 := by rw [hb,Matrix.vecMul_vecMulVec,hs,zero_smul]
    have hBs':Matrix.vecMul s' B=0 := by rw [hb,Matrix.vecMul_vecMulVec,hs',zero_smul]
    have he0 := singleton_common_column_inactive h B G X (hE B hB) t c p hG hX e he a s hs ha hothers hc hU hBs
    have hf0 := singleton_common_column_inactive h B G X (hE B hB) t c p hG hX f hf a' s' hs' ha' hothers' hc' hU' hBs'
    change T.beta B i=0
    by_cases hie:i=e
    · simpa [hie] using he0
    by_cases hif:i=f
    · simpa [hif] using hf0
    apply hE B hB
    intro hh
    rcases Finset.mem_union.mp hh with hG'|hX'
    · exact hi (Finset.mem_union_left _ hG')
    · exact hi (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hif,Finset.mem_erase.mpr ⟨hie,hX'⟩⟩))
  have hrow := common_column_row_mass E t ht hcol
  have hmass := row_mass_to_V h.rotate.rotate L E hβ
  rw [hp] at hmass
  have hUbound := activeU_finrank_le T L
  change Module.finrank K (activeU T L)≤L.card at hUbound
  change 3*Module.finrank K (rowAggregate E)≤Module.finrank K (activeU T L) at hmass
  have he' : f∈X.erase e := Finset.mem_erase.mpr ⟨hef.symm,hf⟩
  have hcard : ((X.erase e).erase f).card=2 := by rw [Finset.card_erase_of_mem he',Finset.card_erase_of_mem he,hX4]
  have hL : L.card≤5 := by
    change (G∪(X.erase e).erase f).card≤5
    have hh := Finset.card_union_le (s:=G) (t:=(X.erase e).erase f)
    omega
  omega

#print axioms common_column_row_mass
#print axioms uniform_common_column_impossible
end M3PlaneFilter

/- SOURCE UniformPencil.lean -/

/-! A two-dimensional supported native B pencil containing an actual
rank-one old term and any independent physical column has a second
rank-one endpoint. The only possible repeated-root normal form is the
off-diagonal pencil excluded by the six-extra support theorem. -/
open scoped BigOperators Matrix
namespace M3PlaneFilter
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem second_B_endpoint_from_decomp
    {T:MatrixTape K P Q S I} (h:T.BrentExact) (hp:Fintype.card P=3)
    (E:Submodule K (Matrix S Q K))
    (t₀ t₁:S→K) (b₀ u v:Q→K)
    (ht₀:t₀≠0) (hb₀:b₀≠0) (hv:v≠0)
    (ht:LinearIndependent K (![t₀,t₁] : Fin 2→S→K))
    (hB₀:Matrix.vecMulVec t₀ b₀∈E)
    (hB₁:Matrix.vecMulVec t₀ u+Matrix.vecMulVec t₁ v∈E)
    (R:Submodule K (Q→K)) (hR:Module.finrank K R≤2)
    (hbR:b₀∈R) (huR:u∈R) (hvR:v∈R)
    (G X:Finset I) (hG:activeSlice T.rotate.rotate (Matrix.vecMulVec t₀ b₀)=G)
    (hG3:G.card=3) (hX:X.card≤4) (hE:supported T.rotate.rotate (G∪X) E) :
    ∃ t:S→K,∃ b:Q→K,t∉K∙t₀ ∧ b≠0 ∧ Matrix.vecMulVec t b∈E := by
  classical
  obtain ⟨s₀,s₁,hs₀₀,hs₀₁,hs₁₀,hs₁₁⟩ := dual_pair t₀ t₁ ht
  have ht₁ := (linearIndependent_fin2.mp ht).1
  change t₁≠0 at ht₁
  have hnot (x y:K) (hy:y≠0) : x • t₀+y • t₁∉K∙t₀ := by
    intro hn
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hn
    have hh := congrArg (dotProduct s₁) hz
    rw [dotProduct_smul,hs₁₀,smul_zero,dotProduct_add,dotProduct_smul,dotProduct_smul,hs₁₀,hs₁₁,smul_zero,smul_eq_mul,mul_one,zero_add] at hh
    exact hy hh.symm
  by_cases hvb:v∈K∙b₀
  · obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp hvb
    have hd0:d≠0 := by intro hzero; apply hv; rw [← hd,hzero,zero_smul]
    by_cases hub:u∈K∙b₀
    · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hub
      refine ⟨c • t₀+d • t₁,b₀,hnot c d hd0,hb₀,?_⟩
      have hh : Matrix.vecMulVec (c • t₀+d • t₁) b₀=
          Matrix.vecMulVec t₀ u+Matrix.vecMulVec t₁ v := by
        ext i j
        rw [← hc,← hd]
        simp [Matrix.vecMulVec_apply] <;> ring
      rw [hh]
      exact hB₁
    · have hu0:u≠0 := by intro hz; exact hub (by rw [hz]; exact Submodule.zero_mem _)
      have hbu : LinearIndependent K (![b₀,u] : Fin 2→Q→K) := by
        apply linearIndependent_fin2.mpr
        refine ⟨hu0,?_⟩
        intro c hc
        change c • u=b₀ at hc
        have hc0:c≠0 := by intro hz; rw [hz,zero_smul] at hc; exact hb₀ hc.symm
        apply hub
        refine Submodule.mem_span_singleton.mpr ⟨c⁻¹,?_⟩
        rw [← hc,smul_smul,inv_mul_cancel₀ hc0,one_smul]
      have htt : LinearIndependent K (![t₀,d • t₁] : Fin 2→S→K) := by
        apply linearIndependent_fin2.mpr
        refine ⟨smul_ne_zero hd0 ht₁,?_⟩
        intro c hc
        have hh := congrArg (dotProduct s₀) hc
        change dotProduct s₀ (c • (d • t₁))=dotProduct s₀ t₀ at hh
        rw [dotProduct_smul,dotProduct_smul,hs₀₁,hs₀₀,smul_zero,smul_zero] at hh
        exact zero_ne_one hh
      have hB : Matrix.vecMulVec t₀ u+Matrix.vecMulVec (d • t₁) b₀∈E := by
        convert hB₁ using 1
        ext i j
        rw [← hd]
        simp [Matrix.vecMulVec_apply] <;> ring
      have hh := offdiag_B_support_six h hp t₀ (d • t₁) b₀ u ht₀ hb₀ htt hbu
        G hG hG3 X (hE _ hB)
      omega
  · have hli : LinearIndependent K (![v,b₀] : Fin 2→Q→K) := by
      apply linearIndependent_fin2.mpr
      exact ⟨hb₀,fun c hc=>hvb (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)⟩
    have hspan : R=Submodule.span K ({v,b₀}:Set (Q→K)) := by
      have hset : Set.range (![v,b₀] : Fin 2→Q→K)={v,b₀} := by
        ext w
        simp [Fin.exists_fin_two,or_comm]
      have hdim := finrank_span_eq_card hli
      rw [Fintype.card_fin,hset] at hdim
      apply (Submodule.eq_of_le_of_finrank_le ?_ (by omega)).symm
      exact Submodule.span_le.mpr (by intro w hw; simp at hw; rcases hw with rfl|rfl; exact hvR; exact hbR)
    obtain ⟨x,y,hx₁,hx₂,hy₁,hy₂⟩ := dual_pair v b₀ hli
    have hu := span_pair_coords v b₀ x y u hx₁ hx₂ hy₁ hy₂ (hspan ▸ huR)
    let d := dotProduct x u
    let c := dotProduct y u
    refine ⟨d • t₀+t₁,v,?_,hv,?_⟩
    · simpa using hnot d 1 one_ne_zero
    have hh : Matrix.vecMulVec (d • t₀+t₁) v=
        (Matrix.vecMulVec t₀ u+Matrix.vecMulVec t₁ v)-c • Matrix.vecMulVec t₀ b₀ := by
      ext i j
      change ((d • t₀+t₁) i)*v j=(t₀ i*u j+t₁ i*v j)-c*(t₀ i*b₀ j)
      have huj := congrFun hu j
      change u j=d*v j+c*b₀ j at huj
      rw [huj]
      simp
      ring
    rw [hh]
    exact E.sub_mem hB₁ (E.smul_mem c hB₀)

#print axioms second_B_endpoint_from_decomp
end M3PlaneFilter

/- SOURCE UniformEndpoint.lean -/

/-! Obtain the native second endpoint from the physical aggregate of the
actual plane-seven test family, avoiding any coordinate assumption. -/
open scoped BigOperators Matrix
namespace M3PlaneFilter
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem pair_linearIndependent_flip {M:Type*} [AddCommGroup M] [Module K M]
    (x y:M) (h:LinearIndependent K (![x,y] : Fin 2→M)) :
    LinearIndependent K (![y,x] : Fin 2→M) := by
  apply (linearIndependent_equiv' (Equiv.swap (0:Fin 2) 1) (f:=![x,y]) (g:=![y,x]) ?_).mpr h
  funext k
  fin_cases k <;> simp [Equiv.swap_apply_def]

theorem outer_in_aggregate_columns
    (E:Submodule K (Matrix S Q K)) (t:S→K) (b:Q→K)
    (hb:b≠0) (hB:Matrix.vecMulVec t b∈E) : t∈colAggregate E := by
  obtain ⟨j,hj⟩ := M3Pointcap.exists_nonzero_coord hb
  have hh := (test_le_doubleBank E hB).1 j
  have he : b j • t∈colAggregate E := by
    convert hh using 1
    funext k
    simp [Matrix.vecMulVec_apply,mul_comm]
  have he' := Submodule.smul_mem (colAggregate E) (b j)⁻¹ he
  rwa [smul_smul,inv_mul_cancel₀ hj,one_smul] at he'

theorem outer_in_aggregate_rows
    (E:Submodule K (Matrix S Q K)) (t:S→K) (b:Q→K)
    (ht:t≠0) (hB:Matrix.vecMulVec t b∈E) : b∈rowAggregate E := by
  unfold rowAggregate
  apply outer_in_aggregate_columns _ b t ht
  rw [← Matrix.transpose_vecMulVec]
  exact Submodule.mem_map.mpr ⟨_,hB,rfl⟩

theorem second_B_endpoint
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (hp:Fintype.card P=3) (E:Submodule K (Matrix S Q K))
    (t₀:S→K) (b₀:Q→K) (ht₀:t₀≠0) (hb₀:b₀≠0)
    (hB₀:Matrix.vecMulVec t₀ b₀∈E)
    (G X:Finset I) (hG:activeSlice T.rotate.rotate (Matrix.vecMulVec t₀ b₀)=G)
    (hG3:G.card=3) (hX:X.card≤4)
    (hE:supported T.rotate.rotate (G∪X) E)
    (B₁:Matrix S Q K) (hB₁:B₁∈E) (hB₁not:B₁∉pointBank t₀) :
    ∃ t:S→K,∃ b:Q→K,t∉K∙t₀ ∧ b≠0 ∧ Matrix.vecMulVec t b∈E := by
  classical
  have hmass := col_mass_to_U h.rotate.rotate (G∪X) E hE
  have hrowmass := row_mass_to_V h.rotate.rotate (G∪X) E hE
  rw [hp] at hmass hrowmass
  have hUb := activeU_finrank_le T.rotate.rotate (G∪X)
  have hVb := activeU_finrank_le T (G∪X)
  change 3*Module.finrank K (rowAggregate E)≤Module.finrank K (activeU T (G∪X)) at hrowmass
  have h7 : (G∪X).card≤7 := by
    have hh := Finset.card_union_le (s:=G) (t:=X)
    omega
  have hR : Module.finrank K (rowAggregate E)≤2 := by omega
  have htH := outer_in_aggregate_columns E t₀ b₀ hb₀ hB₀
  have hbR := outer_in_aggregate_rows E t₀ b₀ ht₀ hB₀
  let H := colAggregate E
  let R := rowAggregate E
  have hHle:Module.finrank K H≤2:=by dsimp [H];omega
  have hH : Module.finrank K H=2 := by
    have hle : K∙t₀≤H := (Submodule.span_singleton_le_iff_mem _ _).mpr htH
    have hr:Module.finrank K (K∙t₀)=1 := finrank_span_singleton ht₀
    by_contra hn
    have hdim : Module.finrank K H≤1 := by omega
    have he := Submodule.eq_of_le_of_finrank_le hle (by omega)
    apply hB₁not
    intro j
    have hmem := (test_le_doubleBank E hB₁).1 j
    change (fun s=>B₁ s j)∈H at hmem
    rwa [← he] at hmem
  obtain ⟨t₁,ht₁,hli,hspan⟩ := pair_basis_of_nonzero H hH t₀ htH ht₀
  have hli' := pair_linearIndependent_flip t₁ t₀ hli
  obtain ⟨s₀,s₁,hs₀₀,hs₀₁,hs₁₀,hs₁₁⟩ := dual_pair t₀ t₁ hli'
  have hspan' : H=Submodule.span K ({t₀,t₁}:Set (S→K)) := by
    rw [hspan]
    congr 1
    ext x
    simp [or_comm]
  let u := rowApply s₀ B₁
  let v := rowApply s₁ B₁
  have hbank : B₁∈doubleBank H R := test_le_doubleBank E hB₁
  have hdecomp : B₁=Matrix.vecMulVec t₀ u+Matrix.vecMulVec t₁ v :=
    doubleBank_decomp H R t₀ t₁ s₀ s₁ hspan' hs₀₀ hs₀₁ hs₁₀ hs₁₁ B₁ hbank
  have hv:v≠0 := by
    intro he
    apply hB₁not
    rw [hdecomp,he,Matrix.vecMulVec_zero,add_zero]
    intro j
    have hh := Submodule.smul_mem (K∙t₀) (u j) (Submodule.mem_span_singleton_self t₀)
    convert hh using 1
    funext s
    simp [Matrix.vecMulVec_apply,mul_comm]
  exact second_B_endpoint_from_decomp h hp E t₀ t₁ b₀ u v ht₀ hb₀ hv hli'
    hB₀ (hdecomp ▸ hB₁) R hR hbR
    (rowApply_mem_rowBank H R B₁ hbank s₀) (rowApply_mem_rowBank H R B₁ hbank s₁)
    G X hG hG3 hX hE

#print axioms pair_linearIndependent_flip
#print axioms outer_in_aggregate_columns
#print axioms outer_in_aggregate_rows
#print axioms second_B_endpoint
end M3PlaneFilter

/- SOURCE UniformRowRemoval.lean -/

/-! Remove the old rank-three B atom from a second rank-one B endpoint.
The two singleton extras vanish in the old physical column component;
the remaining double group occupies one physical W row. -/
open scoped BigOperators Matrix
namespace M3PlaneFilter
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem outside_old_row_independent
    (T:MatrixTape K P Q S I) (G:Finset I) (hG:G.card=3)
    (b₀:Q→K) (hb₀:b₀≠0)
    (hcap:PointCapacity T.reverse.rotate.rotate)
    (hU:∀ i∈G,(T.U i).transpose∈pointBank b₀)
    (e:I) (he:e∉G) (a:P→K) (b:Q→K)
    (hE:T.U e=Matrix.vecMulVec a b) :
    b∉K∙b₀ := by
  intro hb
  have he' : (T.U e).transpose∈pointBank b₀ := by
    rw [hE,Matrix.transpose_vecMulVec]
    intro p
    have hh := Submodule.smul_mem (K∙b₀) (a p) hb
    convert hh using 1
    funext q
    simp [Matrix.vecMulVec_apply,mul_comm]
  have h4 := hcap b₀ hb₀ (insert e G) (by
    intro i hi
    change (T.U i).transpose∈pointBank b₀
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact he'
    · exact hU i hi)
  rw [Finset.card_insert_of_notMem he,hG] at h4
  omega

theorem singleton_zero_old_column
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (B:Matrix S Q K) (G X:Finset I) (hβ:∀ i∉G∪X,T.beta B i=0)
    (b₀:Q→K) (hU:∀ i∈G,(T.U i).transpose∈pointBank b₀)
    (c:I→S→K) (p:I→P→K)
    (hX:∀ i∈X,T.W i=Matrix.vecMulVec (c i) (p i))
    (e:I) (he:e∈X) (heG:e∉G) (a:P→K)
    (ha:dotProduct (p e) a=1)
    (hothers:∀ i∈X,i≠e→dotProduct (p i) a=0)
    (s:S→K) (hBs:Matrix.vecMul s B=0) (hβe:T.beta B e≠0)
    (u:P→K) (hu:u≠0) (b:Q→K) (hnb:b∉K∙b₀) (hUe:T.U e=Matrix.vecMulVec u b) :
    wRow T s e=0 := by
  classical
  obtain ⟨q,hq₀,hq⟩ := exists_off_rowline_probe b₀ b hnb
  have hGkill : ∀ i∈G,(T.U i).mulVec q=0 := by
    intro i hi
    obtain ⟨v,hv⟩ := pointBank_outer_exists b₀ (T.U i).transpose (hU i hi)
    have heq : T.U i=Matrix.vecMulVec v b₀ := by
      simpa [Matrix.transpose_vecMulVec,Matrix.transpose_transpose] using congrArg Matrix.transpose hv
    rw [heq,Matrix.vecMulVec_mulVec,hq₀]
    simp
  have hsum := congrArg (rightApply q) (B_probe_sum h B (G∪X) hβ a s)
  rw [map_sum] at hsum
  simp_rw [map_smul] at hsum
  rw [hBs,Matrix.vecMulVec_zero,map_zero,Finset.sum_eq_single e] at hsum
  · have hh : rightApply q (T.U e)≠0 := by
      change (T.U e).mulVec q≠0
      rw [hUe,Matrix.vecMulVec_mulVec]
      exact smul_ne_zero (show MulOpposite.op (dotProduct b q)≠0 from by simpa using hq) hu
    have he0 := (smul_eq_zero.mp hsum).resolve_right hh
    have he1 := (mul_eq_zero.mp he0).resolve_left hβe
    rw [wRow_outer T s e (c e) (p e) (hX e he),smul_dotProduct,ha,smul_eq_mul,mul_one] at he1
    rw [wRow_outer T s e (c e) (p e) (hX e he),he1,zero_smul]
  · intro j hj hje
    rcases Finset.mem_union.mp hj with hj|hj
    · change _ • (T.U j).mulVec q=0
      rw [hGkill j hj,smul_zero]
    · rw [wRow_outer T s j (c j) (p j) (hX j hj),smul_dotProduct,hothers j hj hje,smul_zero,mul_zero,zero_smul]
  · exact fun hn=>False.elim (hn (Finset.mem_union_right _ he))

theorem kill_old_B_by_single_row
    {T:MatrixTape K P Q S I} (h:T.BrentExact) (hp:Fintype.card P=3)
    (B:Matrix S Q K) (t₀:S→K) (b₀:Q→K) (ht₀:t₀≠0) (hb₀:b₀≠0)
    (G X:Finset I) (hG:activeSlice T.rotate.rotate (Matrix.vecMulVec t₀ b₀)=G)
    (hG3:G.card=3) (hβ:∀ i∉G∪X,T.beta B i=0)
    (s:S→K) (hs:dotProduct s t₀=1) (hBs:Matrix.vecMul s B=0)
    (p₀:P→K) (hp₀:p₀≠0) (hX:∀ i∈X,wRow T s i∈K∙p₀)
    (A₀:Finset I) (hA₀:A₀.card=3) (hdisj:Disjoint G A₀)
    (hcap:PointCapacity T.rotate.reverse.rotate)
    (hA:∀ i∈A₀,(T.W i).transpose∈pointBank p₀) :
    ∀ i∈G,T.beta B i=0 := by
  classical
  intro i hi
  by_contra hn
  have hGbank := rankOne_support3_bank h.rotate.rotate t₀ b₀ ht₀ hb₀ hp (hG ▸ hG3)
  rw [hG] at hGbank
  obtain ⟨p,hpW⟩ := pointBank_outer_exists t₀ (T.W i) (hGbank ▸ activeU_mem T.rotate.rotate G i hi)
  have hp0 : p∈K∙p₀ := by
    by_contra hpn
    obtain ⟨a,ha₀,ha⟩ := exists_off_rowline_probe p₀ p hpn
    have hzero : ∀ j∈X,dotProduct (wRow T s j) a=0 := by
      intro j hj
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hX j hj)
      rw [← hc,smul_dotProduct,ha₀,smul_zero]
    have hsum := B_probe_sum h B (G∪X) hβ a s
    rw [hBs,Matrix.vecMulVec_zero] at hsum
    have hsum' : (∑ j∈G,(T.beta B j*dotProduct (wRow T s j) a) • T.U j)=0 := by
      rw [← hsum]
      apply Finset.sum_subset (Finset.subset_union_left)
      intro j hj hjG
      have hjX := (Finset.mem_union.mp hj).resolve_left hjG
      rw [hzero j hjX,mul_zero,zero_smul]
    let G' := activeSlice T.rotate.rotate (Matrix.vecMulVec t₀ b₀)
    have hli := rankOne_support3_V_independent h.rotate.rotate t₀ b₀ ht₀ hb₀ hp (hG ▸ hG3)
    have hsum'' : (∑ j:{j//j∈G'},(T.beta B j.val*dotProduct (wRow T s j.val) a) • T.U j.val)=0 := by
      calc
        _ = ∑ j∈G',(T.beta B j*dotProduct (wRow T s j) a) • T.U j :=
          (Finset.sum_subtype G' (fun _=>Iff.rfl) (fun j=>(T.beta B j*dotProduct (wRow T s j) a) • T.U j)).symm
        _ = 0 := by simpa [G',hG] using hsum' 
    have hcoef := (Fintype.linearIndependent_iff.mp hli) _ hsum'' ⟨i,by change i∈G'; rw [show G'=G from hG]; exact hi⟩
    change T.beta B i*dotProduct (wRow T s i) a=0 at hcoef
    rw [wRow_outer T s i t₀ p hpW,hs,one_smul] at hcoef
    exact ha ((mul_eq_zero.mp hcoef).resolve_left hn)
  have hWi : (T.W i).transpose∈pointBank p₀ := by
    rw [hpW,Matrix.transpose_vecMulVec]
    intro s'
    have hh := Submodule.smul_mem (K∙p₀) (t₀ s') hp0
    convert hh using 1
    funext p'
    simp [Matrix.vecMulVec_apply,mul_comm]
  have hiA:i∉A₀ := fun hh=>Finset.disjoint_left.mp hdisj hi hh
  have h4 := hcap p₀ hp₀ (insert i A₀) (by
    intro j hj
    change (T.W j).transpose∈pointBank p₀
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hWi
    · exact hA j hj)
  rw [Finset.card_insert_of_notMem hiA,hA₀] at h4
  omega

#print axioms outside_old_row_independent
#print axioms singleton_zero_old_column
#print axioms kill_old_B_by_single_row
end M3PlaneFilter

/- SOURCE UniformTerminal.lean -/

/-! No old B support remains at the second endpoint. Literal W probes
separating the exterior A-labelled factors then force every active U
factor into a single physical row pointbank. -/
open scoped BigOperators Matrix
namespace M3PlaneFilter
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem rankone_B_isolated_support_three
    {T:MatrixTape K P Q S I} (h:T.BrentExact) (hp:Fintype.card P=3)
    (t:S→K) (b:Q→K) (ht:t≠0) (hb:b≠0)
    (X:Finset I) (hβ:∀ i∉X,T.beta (Matrix.vecMulVec t b) i=0)
    (hiso:∀ e∈X,∃ a:P→K,∃ s:S→K,dotProduct (wRow T s e) a≠0 ∧
      ∀ i∈X,i≠e→dotProduct (wRow T s i) a=0)
    (hcap:PointCapacity T.reverse.rotate.rotate) :
    CAtom T.rotate.rotate (activeSlice T.rotate.rotate (Matrix.vecMulVec t b)) := by
  classical
  let B := Matrix.vecMulVec t b
  let L := activeSlice T.rotate.rotate B
  have hL : ∀ i∈L,(T.U i).transpose∈pointBank b := by
    intro i hi
    have hne:T.beta B i≠0 := (Finset.mem_filter.mp hi).2
    have hiX : i∈X := by by_contra hn; exact hne (hβ i hn)
    obtain ⟨a,s,hs,hzero⟩ := hiso i hiX
    have he := single_B_probe h B X hβ a s i hiX hzero
    rw [show B=Matrix.vecMulVec t b from rfl,Matrix.vecMul_vecMulVec] at he
    have hc:T.beta B i*dotProduct (wRow T s i) a≠0 := mul_ne_zero hne hs
    have he' := congrArg (fun M:Matrix P Q K=>(T.beta B i*dotProduct (wRow T s i) a)⁻¹ • M) he
    rw [smul_smul,inv_mul_cancel₀ hc,one_smul] at he'
    change (T.U i).transpose∈pointBank b
    rw [he']
    intro p
    have hh := Submodule.smul_mem (K∙b)
      ((T.beta B i*dotProduct (wRow T s i) a)⁻¹*a p*dotProduct s t)
      (Submodule.mem_span_singleton_self b)
    convert hh using 1
    funext q
    simp [Matrix.vecMulVec_apply]
    ring
  have hcard := hcap b hb L hL
  have hmass := rankOne_support_mass h.rotate.rotate t b ht hb
  rw [hp] at hmass
  change 3≤L.card at hmass
  have hLcard:L.card=3:=by omega
  exact ⟨hLcard,t,b,ht,hb,rfl⟩

/-- Literal exact plane-seven one-miss criterion. All geometry is
spelled out: two singleton A row probes, one remaining row group,
and separating literal W probes on the four extra labels. -/
theorem exact_uniform_one_miss_local [IsAlgClosed K]
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21)
    (aC r:Fin 3→K) (haC:aC≠0) (hr:r≠0)
    (hC3:(activeSlice T (Matrix.vecMulVec aC r)).card=3)
    (t₀ b₀:Fin 3→K) (ht₀:t₀≠0) (hb₀:b₀≠0)
    (hr₀:dotProduct r t₀=0)
    (G X:Finset I) (hG:activeSlice T.rotate.rotate (Matrix.vecMulVec t₀ b₀)=G)
    (hG3:G.card=3) (hX4:X.card=4) (hdisj:Disjoint G X)
    (hI₀:∀ i∈G∪X,wRow T r i=0)
    (hn:∀ i∈Finset.univ\(G∪X),wRow T r i≠0)
    (c p:I→Fin 3→K) (hWX:∀ i∈X,T.W i=Matrix.vecMulVec (c i) (p i))
    (e f:I) (he:e∈X) (hf:f∈X) (hef:e≠f)
    (a a':Fin 3→K) (ha:dotProduct (p e) a=1) (ha':dotProduct (p f) a'=1)
    (hothers:∀ i∈X,i≠e→dotProduct (p i) a=0)
    (hothers':∀ i∈X,i≠f→dotProduct (p i) a'=0)
    (hce:c e∉K∙t₀) (hcf:c f∉K∙t₀)
    (p₀:Fin 3→K) (hp₀:p₀≠0)
    (hrest:∀ i∈X,i≠e→i≠f→p i∈K∙p₀)
    (A₀:Finset I) (hA₀:A₀.card=3) (hGA₀:Disjoint G A₀)
    (hA:∀ i∈A₀,(T.W i).transpose∈pointBank p₀)
    (hiso:∀ e∈X,∃ a:Fin 3→K,∃ s:Fin 3→K,dotProduct (wRow T s e) a≠0 ∧
      ∀ i∈X,i≠e→dotProduct (wRow T s i) a=0) :
    ∃ t b:Fin 3→K,t∉K∙t₀ ∧ b≠0 ∧
      CAtom T.rotate.rotate (activeSlice T.rotate.rotate (Matrix.vecMulVec t b)) ∧
      activeSlice T.rotate.rotate (Matrix.vecMulVec t b)⊆X := by
  classical
  let E := planeBFamily T r (G∪X)
  have h7:(G∪X).card=7 := by rw [Finset.card_union_of_disjoint hdisj,hG3,hX4]
  have h2:Module.finrank K E=2 := exact_seven_B_family h hI aC r haC hr hC3
    (G∪X) h7 hI₀ hn
  have hEB : supported T.rotate.rotate (G∪X) E := by
    intro B hB i hi
    exact (planeBFamily_membership T r (G∪X) B).mp hB |>.2 i hi
  have hE₀:Matrix.vecMulVec t₀ b₀∈E := by
    apply (planeBFamily_membership T r (G∪X) _).mpr
    constructor
    · rw [leftApply_eq_vecMul,Matrix.vecMul_vecMulVec,hr₀,zero_smul]
    · intro i hi
      by_contra hn'
      have hiG : i∈G := by rw [← hG]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn'⟩
      exact hi (Finset.mem_union_left _ hiG)
  have hGbank := rankOne_support3_bank h.rotate.rotate t₀ b₀ ht₀ hb₀ (by simp) (hG ▸ hG3)
  rw [hG] at hGbank
  have hWG:∀ i∈G,T.W i∈pointBank t₀ := fun i hi=>hGbank ▸ activeU_mem T.rotate.rotate G i hi
  have hUG:∀ i∈G,(T.U i).transpose∈pointBank b₀ := by
    intro i hi
    exact rankOne_support3_transpose_bank h.rotate.rotate t₀ b₀ ht₀ hb₀ (by simp) (hG ▸ hG3) i (hG.symm ▸ hi)
  obtain ⟨s,hs₀,hse⟩ := exists_off_rowline_probe t₀ (c e) hce
  obtain ⟨s',hs'₀,hs'f⟩ := exists_off_rowline_probe t₀ (c f) hcf
  have hmin := exact_minimal21 h hI
  have hex : ∃ B∈E,B∉pointBank t₀ := by
    by_contra! hcol
    exact uniform_common_column_impossible h (by simp) E h2 G X hG3 hX4 hdisj hEB
      t₀ ht₀ c p hWG hWX e f he hf hef a a' s s' (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm]) ha ha' hothers hothers'
      (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm]) (minimal_U_nonzero hmin e) (minimal_U_nonzero hmin f) hcol
  obtain ⟨B,hB,hBn⟩ := hex
  obtain ⟨t,b,ht,hb,hE'⟩ := second_B_endpoint h (by simp) E t₀ b₀ ht₀ hb₀
    hE₀ G X hG hG3 (by omega) hEB B hB hBn
  have hli : LinearIndependent K (![t,t₀] : Fin 2→Fin 3→K) :=
    linearIndependent_fin2.mpr ⟨ht₀,fun c hc=>ht (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)⟩
  obtain ⟨s₁,s₀,hs₁₁,hs₁₀,hs₀₁,hs₀₀⟩ := dual_pair t t₀ hli
  let B' := Matrix.vecMulVec t b
  have hβ : ∀ i∉G∪X,T.beta B' i=0 := hEB B' hE'
  have hB₁:Matrix.vecMul s₁ B'=b := by rw [show B'=Matrix.vecMulVec t b from rfl,Matrix.vecMul_vecMulVec,hs₁₁,one_smul]
  have hB₀:Matrix.vecMul s₀ B'=0 := by rw [show B'=Matrix.vecMulVec t b from rfl,Matrix.vecMul_vecMulVec,hs₀₁,zero_smul]
  obtain ⟨hβe,hce',heU⟩ := singleton_B_rankone_active h B' G X hβ t₀ c p hWG hWX
    e he a s₁ hs₁₀ ha hothers b hb hB₁
  obtain ⟨hβf,hcf',hfU⟩ := singleton_B_rankone_active h B' G X hβ t₀ c p hWG hWX
    f hf a' s₁ hs₁₀ ha' hothers' b hb hB₁
  have heG:e∉G := fun hh=>Finset.disjoint_left.mp hdisj hh he
  have hfG:f∉G := fun hh=>Finset.disjoint_left.mp hdisj hh hf
  have hUcap := exact_point_capacity3 h.reverse.rotate.rotate hI
  have hnb := outside_old_row_independent T G hG3 b₀ hb₀ hUcap hUG e heG _ b heU
  have he0 : wRow T s₀ e=0 := by
    apply singleton_zero_old_column h B' G X hβ b₀ hUG c p hWX e he heG a ha hothers
      s₀ hB₀ hβe _ ?_ b hnb heU
    intro hz
    exact minimal_U_nonzero hmin e (by rw [heU,hz,Matrix.zero_vecMulVec])
  have hf0 : wRow T s₀ f=0 := by
    apply singleton_zero_old_column h B' G X hβ b₀ hUG c p hWX f hf hfG a' ha' hothers'
      s₀ hB₀ hβf _ ?_ b hnb hfU
    intro hz
    exact minimal_U_nonzero hmin f (by rw [hfU,hz,Matrix.zero_vecMulVec])
  have hXlane : ∀ i∈X,wRow T s₀ i∈K∙p₀ := by
    intro i hi
    by_cases hie:i=e
    · rw [hie,he0]; exact Submodule.zero_mem _
    by_cases hif:i=f
    · rw [hif,hf0]; exact Submodule.zero_mem _
    rw [wRow_outer T s₀ i (c i) (p i) (hWX i hi)]
    exact Submodule.smul_mem _ _ (hrest i hi hie hif)
  have hGkill := kill_old_B_by_single_row h (by simp) B' t₀ b₀ ht₀ hb₀ G X hG hG3 hβ
    s₀ hs₀₀ hB₀ p₀ hp₀ hXlane A₀ hA₀ hGA₀
    (exact_point_capacity3 h.rotate.reverse.rotate hI) hA
  have hβ' : ∀ i∉X,T.beta B' i=0 := by
    intro i hi
    by_cases hiG:i∈G
    · exact hGkill i hiG
    · exact hβ i (fun hh=>(Finset.mem_union.mp hh).elim hiG hi)
  have ht0:t≠0 := fun he=>ht (by rw [he]; exact Submodule.zero_mem _)
  have hatom := rankone_B_isolated_support_three h (by simp) t b ht0 hb X hβ' hiso hUcap
  refine ⟨t,b,ht,hb,hatom,?_⟩
  intro i hi
  by_contra hn'
  exact (Finset.mem_filter.mp hi).2 (hβ' i hn')

#print axioms rankone_B_isolated_support_three
#print axioms exact_uniform_one_miss_local
end M3PlaneFilter
