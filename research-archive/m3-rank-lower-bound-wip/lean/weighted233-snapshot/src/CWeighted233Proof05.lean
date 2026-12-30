import CWeighted233Proof04
import LiteralFiveCapacity

/-! Canonical source body: Weighted233ExceptionalProjectionDual -/

namespace M3Weighted233
open M3Foundation M3Native M3Atoms M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem exceptionalV_w0 (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3)
    (hs:C.vStar j h) (hz:C.P.f (C.uvec j) h=0):C.w j 0≠0:=by
  classical
  intro hz0
  have hex:=vStar_omitted_exception C hT ha ha1 j h hs hz
  have hnot:h≠0:=by rcases hex.2.2.2.2 with ⟨he,_⟩|⟨he,_⟩ <;>rw [he] <;>decide
  let l:Fin 6:=if h=1 then 2 else 0
  have htriH:C.P.triH l=0:=by
    rcases hex.2.2.2.2 with ⟨he,_⟩|⟨he,_⟩ <;>simp [l,he,Params.triH]
  have htriI:C.P.triI l=h:=by
    rcases hex.2.2.2.2 with ⟨he,_⟩|⟨he,_⟩ <;>simp [l,he,Params.triI]
  let A:=C.selector j
  let i:Slots:=triSlot l
  let k:Slots:=bSlot 0
  let b:=C.tape.alpha A
  have hi:i∈C.actA j:=(actA_tri C ha ha1 j l).mpr ⟨hs.1 _,by rw [htriI];exact hs.2.1⟩
  have hk:k∈C.actA j:=(actA_bsolo C ha1 j 0).mpr ⟨hs.1 _,g_zero_single_nz C.P ha _ _ hs.2⟩
  have hbi:b i≠0:=(Finset.mem_filter.mp hi).2
  have hbk:b k≠0:=(Finset.mem_filter.mp hk).2
  have hW0:C.Wbar i 0 0=1:=by
    change C.Wbar (triSlot l) 0 0=1
    rw [tri_Wbar C ha1]
    rcases hex.2.2.2.2 with ⟨he,_⟩|⟨he,_⟩ <;>simp [l,he,dyad,Matrix.vecMulVec_apply,Params.triWRow,Params.triH,basisE]
  have hW1:C.Wbar k 0 0= -1:=by
    change C.Wbar (bSlot 0) 0 0= -1
    rw [b_Wbar C ha1];simp [dyad,Matrix.vecMulVec_apply,tau,basisE]
  have hother:∀x:Slots,x∉({i,k}:Finset Slots)→b x*C.Wbar x 0 0=0:=by
    intro x hx
    rcases x with x|x
    · change C.tape.alpha A (triSlot x)*C.Wbar (triSlot x) 0 0=0
      rw [tri_selector_alpha,tri_Wbar C ha1]
      have hxl:x≠l:=fun he=>hx (by simp [i,he])
      by_cases hh:C.P.triI x=h
      · rcases hex.2.2.2.2 with ⟨he,_⟩|⟨he,_⟩ <;>fin_cases x <;>simp [l,he,Params.triH,Params.triI,Params.triWRow,dyad,basisE,Matrix.vecMulVec_apply] at hxl hh ⊢
      · rw [hs.2.2 _ hh] <;>ring
    · rcases x with x|x
      · change C.tape.alpha (C.selector j) (resSlot x)*C.w x 0=0
        rw [selector_coeff C hT ha ha1]
        by_cases he:x=j <;>simp [he,hz0]
      · rcases x with x|x
        · change C.tape.alpha (C.selector j) (bSlot x)*C.Wbar (bSlot x) 0 0=0
          have hnx:x≠0:=fun he=>hx (by simp [k,he])
          rw [b_Wbar C ha1];simp [dyad,Matrix.vecMulVec_apply,basisE,hnx,Ne.symm hnx]
        · change C.tape.alpha (C.selector j) (cSlot x)*C.Wbar (cSlot x) 0 0=0
          rw [vStar_ccoef_zero C j h hs hz x,zero_mul]
  have he:∀ r s:Fin 3,b i*C.tape.V i r s-b k*C.tape.V k r s=0:=by
    intro r s
    have hh:=transformed_native_slice hT A (1:Mat3 K) (Lmat C.P.a) r s 0 0
    change (∑ x:Slots,b x*((1:Mat3 K)*C.tape.V x) r s*C.Wbar x 0 0)=_ at hh
    simp only [Matrix.one_mul] at hh
    rw [show A=dyad (C.vStarCol j h) (basisE h) from vStar_outer C j h hs] at hh
    have hn:(dyad (C.vStarCol j h) (basisE h)) r 0=0:=by simp [dyad,basisE,Matrix.vecMulVec_apply,Ne.symm hnot]
    rw [hn,mul_zero] at hh
    have hh':(∑ x:Slots,b x*C.Wbar x 0 0*C.tape.V x r s)=0:=by
      convert hh using 1
      apply Finset.sum_congr rfl;intro x _;ring
    have hsum: (∑ x∈({i,k}:Finset Slots),b x*C.Wbar x 0 0*C.tape.V x r s)=0:=by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun x _ hx=>by rw [hother x hx,zero_mul])]
      exact hh'
    rw [Finset.sum_insert (by simp [i,k]),Finset.sum_singleton,hW0,hW1,mul_one] at hsum
    linear_combination hsum
  have hprop:C.tape.V k=(b i/b k) • C.tape.V i:=by
    ext r s
    rw [Matrix.smul_apply,smul_eq_mul]
    apply mul_left_cancel₀ hbk
    rw [←mul_assoc]
    have hn:b k*(b i/b k)=b i:=by field_simp [hbk]
    rw [hn]
    linear_combination -he r s
  apply supportFive_propU_forbidden hT.rotate (by decide) (C.vStarCol j h) (basisE h)
    (vStarCol_ne C hT ha ha1 j h hs) (cv_row_ne h) i k (by simp [i,k])
  · rw [←vStar_outer C j h hs];exact hex.1
  · rw [←vStar_outer C j h hs];exact hi
  · rw [←vStar_outer C j h hs];exact hk
  · exact hprop

#print axioms exceptionalV_w0
end M3Weighted233

/-! Canonical source body: Weighted233StarUniqueness -/
/-! Any singleton on the side of an existing dense star is that
star itself. The only possible union of eight support labels has
two independent native rows and a whole old station pointbank. -/
namespace M3Weighted233
open M3Foundation M3Native M3Atoms M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem Params.f_smul (P:Params K) (c:K) (u:Vec3 K):P.f (c • u)=c • P.f u:=by
  funext i;fin_cases i <;>simp [Params.f,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv] <;>ring

theorem Params.g_smul (P:Params K) (c:K) (u:Vec3 K):P.g (c • u)=c • P.g u:=by
  funext i;fin_cases i <;>simp [Params.g,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv] <;>ring

theorem sameU_single_union_bound (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (h:Fin 3)
    (hs:C.uStar j h) (hk:singletonVec (C.uvec k) h):
    (C.actA j∪C.actA k).card≤6+(C.Uoutside j h).card:=by
  classical
  let R:Finset (Fin 9):={j,k}
  let T:Finset (Fin 6):=Finset.univ.filter (fun l=>C.P.triH l=h)
  let D:Finset (Fin 3):=insert h (C.Uoutside j h)
  have hc:∀ l, singletonVec (C.uvec l) h → l∈R →
      C.actA l ⊆slotCover R T {h} D:=by
    intro l hl hR
    apply actA_subset_cover C hT ha ha1 l R T {h} D hR
    · intro i hi _
      simp [T,singletonVec_nonzero_index hl hi]
    · intro i hi _
      simp [singletonVec_nonzero_index hl hi]
    · intro i _ hfi
      by_cases he:i=h
      · simp [D,he]
      · have heq:C.uvec l=(C.uvec l h/C.uvec j h) • C.uvec j:=by
          funext s
          by_cases hsh:s=h
          · subst s;simp [smul_eq_mul,div_mul_cancel₀ _ hs.1.1]
          · simp [hl.2 _ hsh,hs.1.2 _ hsh]
        have hfj:C.P.f (C.uvec j) i≠0:=by
          intro hz
          apply hfi
          rw [heq,C.P.f_smul]
          change (C.uvec l h/C.uvec j h)*C.P.f (C.uvec j) i=0
          rw [hz,mul_zero]
        simp [D,Chart.Uoutside,he,hfj]
  have hsub: C.actA j∪C.actA k⊆slotCover R T {h} D:=
    Finset.union_subset (hc j hs.1 (by simp [R])) (hc k hk (by simp [R]))
  have hle:=Finset.card_le_card hsub
  have hb:=slotCover_card R T {h} D
  have hR:R.card≤2:=by
    calc
      R.card≤({k}:Finset (Fin 9)).card+1:=Finset.card_insert_le _ _
      _=2:=by simp
  have hT':T.card=2:=triRow_card C.P h
  have hD:D.card≤(C.Uoutside j h).card+1:=Finset.card_insert_le _ _
  simp only [Finset.card_singleton] at hb
  omega

theorem sameV_single_union_bound (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (h:Fin 3)
    (hs:C.vStar j h) (hk:singletonVec (C.vvec k) h):
    (C.actA j∪C.actA k).card≤6+(C.Voutside j h).card:=by
  classical
  let R:Finset (Fin 9):={j,k}
  let T:Finset (Fin 6):=Finset.univ.filter (fun l=>C.P.triI l=h)
  let B:Finset (Fin 3):=insert h (C.Voutside j h)
  have hc:∀ l, singletonVec (C.vvec l) h → l∈R →
      C.actA l ⊆slotCover R T B {h}:=by
    intro l hl hR
    apply actA_subset_cover C hT ha ha1 l R T B {h} hR
    · intro i _ hi
      simp [T,singletonVec_nonzero_index hl hi]
    · intro i _ hgi
      by_cases he:i=h
      · simp [B,he]
      · have heq:C.vvec l=(C.vvec l h/C.vvec j h) • C.vvec j:=by
          funext s
          by_cases hsh:s=h
          · subst s;simp [smul_eq_mul,div_mul_cancel₀ _ hs.2.1]
          · simp [hl.2 _ hsh,hs.2.2 _ hsh]
        have hgj:C.P.g (C.vvec j) i≠0:=by
          intro hz
          apply hgi
          rw [heq,C.P.g_smul]
          change (C.vvec l h/C.vvec j h)*C.P.g (C.vvec j) i=0
          rw [hz,mul_zero]
        simp [B,Chart.Voutside,he,hgj]
    · intro i hi _
      simp [singletonVec_nonzero_index hl hi]
  have hsub: C.actA j∪C.actA k⊆slotCover R T B {h}:=
    Finset.union_subset (hc j hs.2 (by simp [R])) (hc k hk (by simp [R]))
  have hle:=Finset.card_le_card hsub
  have hb:=slotCover_card R T B {h}
  have hR:R.card≤2:=by
    calc
      R.card≤({k}:Finset (Fin 9)).card+1:=Finset.card_insert_le _ _
      _=2:=by simp
  have hT':T.card=2:=triCol_card C.P h
  have hB:B.card≤(C.Voutside j h).card+1:=Finset.card_insert_le _ _
  simp only [Finset.card_singleton] at hb
  omega

theorem uStar_unique_singleton (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (h:Fin 3)
    (hs:C.uStar j h) (hk:singletonVec (C.uvec k) h):j=k:=by
  classical
  by_contra hne
  let q:=C.qStar h
  let p:=C.uStarRow j h
  let r:=C.uStarRow k h
  have hj:C.selector j=dyad q p:=uStar_outer C j h hs
  have hk':C.selector k=dyad q r:=testOf_singletonU C _ _ h hk
  let G:=C.actA j∪C.actA k
  have hG:8≤G.card:=same_col_selector_union8 C hT ha ha1 j k hne q p r (qStar_ne C h) hj hk'
  have hcount:G.card≤6+(C.Uoutside j h).card:=sameU_single_union_bound C hT ha ha1 j k h hs hk
  have hO:(C.Uoutside j h).card≤2:=by
    have hh: C.Uoutside j h⊆Finset.univ.erase h:=fun i hi=>Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.1,Finset.mem_univ _⟩
    have he:=Finset.card_le_card hh
    simpa [Finset.card_erase_of_mem] using he
  have hown:C.P.g (C.vvec j) h≠0:=by
    intro hz;have he:=(uStar_omitted_exception C hT ha ha1 j h hs hz).2.1
    omega
  have hV0:=uStar_Vrank C hT ha ha1 j h hs
  have hV1:=Submodule.finrank_mono (native_activeU_mono C.tape.rotate
    (show C.actA j⊆C.actA j∪C.actA k from Finset.subset_union_left))
  change Module.finrank K (activeU C.tape.rotate (C.actA j))≤Module.finrank K (activeU C.tape.rotate G) at hV1
  have hli₀:Function.Injective (![j,k]:Fin 2→Fin 9):=by
    intro i l he
    fin_cases i <;>fin_cases l
    · rfl
    · exact False.elim (hne (show j=k from he))
    · exact False.elim (hne (show k=j from he).symm)
    · rfl
  have hli:LinearIndependent K (![p,r]:Fin 2→Vec3 K):=by
    apply LinearIndependent.of_comp (leftDyadLin q)
    have hh: C.selector ∘ (![j,k]:Fin 2→Fin 9)=leftDyadLin q ∘ (![p,r]:Fin 2→Vec3 K):=by
      funext i;fin_cases i;exact hj;exact hk'
    rw [←hh]
    exact (selectors_independent C hT ha ha1).comp _ hli₀
  let R:=Submodule.span K (Set.range (![p,r]:Fin 2→Vec3 K))
  have hR:Module.finrank K R=2:=by rw [show R=Submodule.span K (Set.range (![p,r]:Fin 2→Vec3 K)) from rfl,finrank_span_eq_card hli,Fintype.card_fin]
  have hRW:rowOnlyBank (P:=Fin 3) R≤activeV C.tape.rotate G:=by
    apply rowBank_from_tests hT.rotate G q (qStar_ne C h) (![p,r]:Fin 2→Vec3 K)
    intro i l hl
    fin_cases i
    · have hnot:l∉C.actA j:=fun hm=>hl (Finset.mem_union.mpr (Or.inl hm))
      have hh:C.tape.rotate.gamma (C.selector j) l=0:=by simpa [Chart.actA,activeSlice] using hnot
      change C.tape.rotate.gamma (dyad q p) l=0
      rw [←hj];exact hh
    · have hnot:l∉C.actA k:=fun hm=>hl (Finset.mem_union.mpr (Or.inr hm))
      have hh:C.tape.rotate.gamma (C.selector k) l=0:=by simpa [Chart.actA,activeSlice] using hnot
      change C.tape.rotate.gamma (dyad q r) l=0
      rw [←hk'];exact hh
  have hW:=((uStar_Wbudget C hT ha ha1 j h hs _ R
    (native_activeV_mono C.tape.rotate (show C.actA j⊆C.actA j∪C.actA k from Finset.subset_union_left)) hRW).2 hown)
  rw [hR] at hW
  change 3+2*2≤Module.finrank K (activeV C.tape.rotate G) at hW
  have hSy:=same_col_union_sylvester hT.rotate q p r (qStar_ne C h)
  have he:activeSlice C.tape.rotate (dyad q p)∪activeSlice C.tape.rotate (dyad q r)=G:=by rw [←hj,←hk'] <;>rfl
  dsimp only at hSy
  rw [he] at hSy
  omega

#print axioms sameU_single_union_bound
#print axioms sameV_single_union_bound
#print axioms uStar_unique_singleton
end M3Weighted233

/-! Canonical source body: Weighted233StarUniquenessDual -/

namespace M3Weighted233
open M3Foundation M3Native M3Atoms M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem same_row_union_sylvester {T:Tape} (h:T.BrentExact)
    (p q r:Vec3 K) (hp:p≠0):
    let G:=activeSlice T (dyad q p)∪activeSlice T (dyad r p)
    Module.finrank K (activeU T G)+Module.finrank K (activeV T G)≤G.card+3:=by
  dsimp only
  let G:=activeSlice T (dyad q p)∪activeSlice T (dyad r p)
  have he:activeSlice T.reverse.rotate (dyad p q)∪activeSlice T.reverse.rotate (dyad p r)=G:=by
    simp [G,dyad,activeSlice_reverse_rotate_outer]
  have hS:=same_col_union_sylvester h.reverse.rotate p q r hp
  dsimp only at hS
  rw [he,activeU_reverse_rotate_rank] at hS
  have ht:=activeU_reverse_rotate_rank T.reverse.rotate G
  have hrev:T.reverse.rotate.reverse.rotate=T:=by cases T;rfl
  rw [hrev] at ht
  rw [←ht] at hS
  change Module.finrank K (activeU T G)+Module.finrank K (activeV T G)≤G.card+3
  omega

theorem colBank_from_tests {T:Tape} (h:T.BrentExact) (G:Finset I) (p:Vec3 K) (hp:p≠0)
    {J:Type*} (q:J→Vec3 K) (hG:∀j i,i∉G→T.gamma (dyad (q j) p) i=0):
    columnBank (Q:=Fin 3) (Submodule.span K (Set.range q))≤activeU T G:=by
  let E:=Submodule.span K (Set.range (fun j=>dyad (q j) p))
  have hE:supported T G E:=supported_span_family G _ hG
  have hR:Submodule.span K (Set.range q)≤colAggregate E:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,hi⟩:=Function.ne_iff.mp hp
    have hm:dyad (q j) p∈E:=Submodule.subset_span ⟨j,rfl⟩
    have hh:(fun r=>dyad (q j) p r i)∈colAggregate E:=Submodule.subset_span ⟨_,hm,i,rfl⟩
    have he:(fun r=>dyad (q j) p r i)=p i • q j:=by funext r;simp [dyad,Matrix.vecMulVec_apply,mul_comm]
    rw [he,Submodule.smul_mem_iff _ (show p i≠0 from hi)] at hh
    exact hh
  intro M hM
  apply columnBank_le_activeU h G E hE
  intro j
  exact hR (hM j)


theorem vStar_unique_singleton (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (h:Fin 3)
    (hs:C.vStar j h) (hk:singletonVec (C.vvec k) h):j=k:=by
  classical
  by_contra hne
  let p:=basisE (K:=K) h
  let q:=C.vStarCol j h
  let r:=C.vStarCol k h
  have hj:C.selector j=dyad q p:=vStar_outer C j h hs
  have hk':C.selector k=dyad r p:=testOf_singletonV C _ _ h hk
  let G:=C.actA j∪C.actA k
  have hG:8≤G.card:=same_row_selector_union8 C hT ha ha1 j k hne p q r (cv_row_ne h) hj hk'
  have hcount:G.card≤6+(C.Voutside j h).card:=sameV_single_union_bound C hT ha ha1 j k h hs hk
  have hO:(C.Voutside j h).card≤2:=by
    have hh: C.Voutside j h⊆Finset.univ.erase h:=fun i hi=>Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.1,Finset.mem_univ _⟩
    have he:=Finset.card_le_card hh
    simpa [Finset.card_erase_of_mem] using he
  have hown:C.P.f (C.uvec j) h≠0:=by
    intro hz;have he:=(vStar_omitted_exception C hT ha ha1 j h hs hz).2.1
    omega
  have hW0:=vStar_Wrank C hT ha ha1 j h hs
  have hW1:=Submodule.finrank_mono (native_activeV_mono C.tape.rotate
    (show C.actA j⊆C.actA j∪C.actA k from Finset.subset_union_left))
  change Module.finrank K (activeV C.tape.rotate (C.actA j))≤Module.finrank K (activeV C.tape.rotate G) at hW1
  have hli₀:Function.Injective (![j,k]:Fin 2→Fin 9):=by
    intro i l he
    fin_cases i <;>fin_cases l
    · rfl
    · exact False.elim (hne (show j=k from he))
    · exact False.elim (hne (show k=j from he).symm)
    · rfl
  have hli:LinearIndependent K (![q,r]:Fin 2→Vec3 K):=by
    apply LinearIndependent.of_comp (outerRightLin p)
    have hh: C.selector ∘ (![j,k]:Fin 2→Fin 9)=outerRightLin p ∘ (![q,r]:Fin 2→Vec3 K):=by
      funext i;fin_cases i;exact hj;exact hk'
    rw [←hh]
    exact (selectors_independent C hT ha ha1).comp _ hli₀
  let R:=Submodule.span K (Set.range (![q,r]:Fin 2→Vec3 K))
  have hR:Module.finrank K R=2:=by rw [show R=Submodule.span K (Set.range (![q,r]:Fin 2→Vec3 K)) from rfl,finrank_span_eq_card hli,Fintype.card_fin]
  have hRV:columnBank (Q:=Fin 3) R≤activeU C.tape.rotate G:=by
    apply colBank_from_tests hT.rotate G p (cv_row_ne h) (![q,r]:Fin 2→Vec3 K)
    intro i l hl
    fin_cases i
    · have hnot:l∉C.actA j:=fun hm=>hl (Finset.mem_union.mpr (Or.inl hm))
      have hh:C.tape.rotate.gamma (C.selector j) l=0:=by simpa [Chart.actA,activeSlice] using hnot
      change C.tape.rotate.gamma (dyad q p) l=0
      rw [←hj];exact hh
    · have hnot:l∉C.actA k:=fun hm=>hl (Finset.mem_union.mpr (Or.inr hm))
      have hh:C.tape.rotate.gamma (C.selector k) l=0:=by simpa [Chart.actA,activeSlice] using hnot
      change C.tape.rotate.gamma (dyad r p) l=0
      rw [←hk'];exact hh
  have hV:=((vStar_Vbudget C hT ha ha1 j h hs _ R
    (native_activeU_mono C.tape.rotate (show C.actA j⊆C.actA j∪C.actA k from Finset.subset_union_left)) hRV).2 hown)
  rw [hR] at hV
  change 3+2*2≤Module.finrank K (activeU C.tape.rotate G) at hV
  have hSy:=same_row_union_sylvester hT.rotate p q r (cv_row_ne h)
  have he:activeSlice C.tape.rotate (dyad q p)∪activeSlice C.tape.rotate (dyad r p)=G:=by rw [←hj,←hk'] <;>rfl
  dsimp only at hSy
  rw [he] at hSy
  omega

#print axioms same_row_union_sylvester
#print axioms colBank_from_tests
#print axioms vStar_unique_singleton
end M3Weighted233

/-! Canonical source body: Weighted233ExceptionalRows -/
/-! Full row-zero response of both exceptional orientations, and
incompatibility with the opposite normal star. -/
namespace M3Weighted233
open M3Foundation
variable {K:Type*} [Field K] [IsAlgClosed K]

def Chart.uException (C:Chart K) (j:Fin 9) (h:Fin 3):Prop:=
  C.uStar j h∧C.P.g (C.vvec j) h=0
def Chart.vException (C:Chart K) (j:Fin 9) (h:Fin 3):Prop:=
  C.vStar j h∧C.P.f (C.uvec j) h=0

theorem uException_index (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3)
    (hs:C.uException j h): (h=1∧C.P.e=0)∨(h=2∧C.P.d=0):=
  (uStar_omitted_exception C hT ha ha1 j h hs.1 hs.2).2.2.2.2

theorem vException_index (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3)
    (hs:C.vException j h): (h=1∧C.P.c=0)∨(h=2∧C.P.b=0):=
  (vStar_omitted_exception C hT ha ha1 j h hs.1 hs.2).2.2.2.2

theorem uException_zero_row (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3)
    (hs:C.uException j h):
    C.Kmat 0 1≠0 ∧ C.Kmat 0 2≠0 ∧
      C.vvec j 1*C.Kmat 0 2=C.vvec j 2*C.Kmat 0 1:=by
  have hex:=uException_index C hT ha ha1 j h hs
  have hu0:C.uvec j 0=0:=hs.1.1.2 _ (by rcases hex with ⟨he,_⟩|⟨he,_⟩ <;>rw [he] <;>decide)
  have hz:=exceptionalU_z0 C hT ha ha1 j h hs.1 hs.2
  have h1:=primary_lift C hT ha ha1 j 0 1 (by decide)
  have h2:=primary_lift C hT ha ha1 j 0 2 (by decide)
  rw [hu0,mul_zero,zero_sub] at h1 h2
  have hp:(1+C.P.a)*sigma 0*C.P.f (C.uvec j) 0*C.vvec j 0≠0:=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 (sigma_ne_zero 0))
      (f_zero_single_nz C.P ha _ _ hs.1.1)) (hs.1.2 0)
  refine ⟨?_,?_,?_⟩
  · intro hn;rw [hn,mul_zero] at h1
    exact mul_ne_zero (neg_ne_zero.mpr hz) (hs.1.2 1) h1
  · intro hn;rw [hn,mul_zero] at h2
    exact mul_ne_zero (neg_ne_zero.mpr hz) (hs.1.2 2) h2
  · apply mul_left_cancel₀ (neg_ne_zero.mpr hz)
    linear_combination C.Kmat 0 2*h1-C.Kmat 0 1*h2

theorem vException_zero_row (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3)
    (hs:C.vException j h):
    C.Kmirror 0 1≠0 ∧ C.Kmirror 0 2≠0 ∧
      C.uvec j 1*C.Kmirror 0 2=C.uvec j 2*C.Kmirror 0 1:=by
  have hex:=vException_index C hT ha ha1 j h hs
  have hv0:C.vvec j 0=0:=hs.1.2.2 _ (by rcases hex with ⟨he,_⟩|⟨he,_⟩ <;>rw [he] <;>decide)
  have hz:=exceptionalV_w0 C hT ha ha1 j h hs.1 hs.2
  have h1:=mirror_lift C hT ha ha1 j 0 1 (by decide)
  have h2:=mirror_lift C hT ha ha1 j 0 2 (by decide)
  rw [hv0,mul_zero,zero_sub] at h1 h2
  refine ⟨?_,?_,?_⟩
  · intro hn;rw [hn,mul_zero] at h1
    exact mul_ne_zero (neg_ne_zero.mpr hz) (hs.1.1 1) h1
  · intro hn;rw [hn,mul_zero] at h2
    exact mul_ne_zero (neg_ne_zero.mpr hz) (hs.1.1 2) h2
  · apply mul_left_cancel₀ (neg_ne_zero.mpr hz)
    linear_combination C.Kmirror 0 2*h1-C.Kmirror 0 1*h2

theorem uStar_primary_nonempty (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.uStar j h):
    ∃s,s≠h∧C.Kmat h s≠0:=
  primary_row_nonempty C hT ha ha1 j h hs.1.1 (fun s _=>hs.2 s)

theorem vStar_mirror_nonempty (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.vStar j h):
    ∃s,s≠h∧C.Kmirror h s≠0:=
  mirror_row_nonempty C hT ha ha1 j h hs.2.1 (fun s _=>hs.1 s)

theorem opposite_stars_exceptional (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (h:Fin 3)
    (hs:C.uStar j h) (hk:C.vStar k h):C.uException j h∧C.vException k h:=by
  refine ⟨⟨hs,?_⟩,⟨hk,?_⟩⟩
  · by_contra hn
    obtain ⟨s,hsh,hs0⟩:=vStar_mirror_nonempty C hT ha ha1 k h hk
    exact hs0 (singleton_Bactive_row_zero C hT ha ha1 j h hs.1 hn s hsh)
  · by_contra hn
    obtain ⟨s,hsh,hs0⟩:=uStar_primary_nonempty C hT ha ha1 j h hs
    exact hs0 (singleton_Cactive_row_zero C hT ha ha1 k h hk.2 hn s hsh)

theorem both_exception_orientations_no_zero_star (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (h i:Fin 3)
    (hs:C.uException j h) (hk:C.vException k i):
    ∀l,¬C.uStar l 0∧¬C.vStar l 0:=by
  intro l
  constructor
  · intro he
    have hg:C.P.g (C.vvec l) 0≠0:=by
      intro hz
      have hh:=uException_index C hT ha ha1 l 0 ⟨he,hz⟩
      rcases hh with ⟨h0,_⟩|⟨h0,_⟩ <;>exact (by decide : (0:Fin 3)≠_) h0
    exact (vException_zero_row C hT ha ha1 k i hk).1
      (singleton_Bactive_row_zero C hT ha ha1 l 0 he.1 hg 1 (by decide))
  · intro he
    have hf:C.P.f (C.uvec l) 0≠0:=by
      intro hz
      have hh:=vException_index C hT ha ha1 l 0 ⟨he,hz⟩
      rcases hh with ⟨h0,_⟩|⟨h0,_⟩ <;>exact (by decide : (0:Fin 3)≠_) h0
    exact (uException_zero_row C hT ha ha1 j h hs).1
      (singleton_Cactive_row_zero C hT ha ha1 l 0 he.2 hf 1 (by decide))

#print axioms uException_zero_row
#print axioms vException_zero_row
#print axioms opposite_stars_exceptional
#print axioms both_exception_orientations_no_zero_star
end M3Weighted233

/-! Canonical source body: Weighted233FiveSpan -/

/-! Literal five-dimensional graph-plus-two-axes cap. This replaces
the obsolete sharp arbitrary-span-four use in the dense terminal. -/
namespace M3Weighted233
open M3Foundation M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def Chart.Vgraph (C:Chart K) (u:Vec3 K):Mat3 K:=
  fun r s=>if r=s then C.Zform u r else rowSign C.P.a r s*u r

def Chart.Vsource (C:Chart K) (f g:Fin 3) : (Vec3 K × K × K)→ₗ[K] Mat3 K where
  toFun x:=Binv*(C.Vgraph x.1+x.2.1 • dyad (basisE f) (basisE f)+x.2.2 • dyad (basisE g) (basisE g))
  map_add' x y:=by
    simp only [Prod.fst_add,Prod.snd_add,add_smul]
    have h:C.Vgraph (x.1+y.1)=C.Vgraph x.1+C.Vgraph y.1:=by
      ext r s
      by_cases hrs:r=s
      · subst s;fin_cases r <;>
          simp [Chart.Vgraph,Chart.Zform,primaryNative,primaryTri,Params.f,sigma,Pi.add_apply,div_eq_mul_inv] <;> ring
      · simp [Chart.Vgraph,hrs,Pi.add_apply,mul_add]
    rw [h]
    simp only [Matrix.mul_add]
    abel
  map_smul' c x:=by
    have h:C.Vgraph (c • x.1)=c • C.Vgraph x.1:=by
      ext r s
      by_cases hrs:r=s
      · subst s;fin_cases r <;>
          simp [Chart.Vgraph,Chart.Zform,primaryNative,primaryTri,Params.f,sigma,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv] <;> ring
      · simp [Chart.Vgraph,hrs,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm]
    simp [h,smul_add,smul_smul,Matrix.mul_smul]
    rw [←smul_smul c x.2.1,←smul_smul c x.2.2,←smul_add,←smul_add,Matrix.mul_smul]

theorem Vsource_rank (C:Chart K) (f g:Fin 3):
    Module.finrank K (C.Vsource f g).range≤5:=by
  have he:=LinearMap.finrank_range_le (C.Vsource f g)
  simpa [Module.finrank_prod,Module.finrank_fintype_fun_eq_card] using he

theorem Vsource_residual_mem (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (f g:Fin 3) (hfg:f≠g) (j:Fin 9)
    (hn:∀i,i≠f→i≠g→C.vvec j i≠0):
    C.tape.V (resSlot j)∈(C.Vsource f g).range:=by
  let x:=C.z j f-C.Zform (C.uvec j) f
  let y:=C.z j g-C.Zform (C.uvec j) g
  have he:C.Vbar (resSlot j)=C.Vgraph (C.uvec j)+x • dyad (basisE f) (basisE f)+y • dyad (basisE g) (basisE g):=by
    ext r s
    by_cases hrs:r=s
    · subst s
      by_cases hf:r=f
      · subst r;simp [Chart.z,Chart.Vgraph,dyad,basisE,hfg,x,y,Matrix.vecMulVec_apply] <;>ring
      · by_cases hg:r=g
        · subst r;simp [Chart.z,Chart.Vgraph,dyad,basisE,hfg.symm,x,y,Matrix.vecMulVec_apply] <;>ring
        · have hz:=primary_own_lift C hT ha ha1 j r (hn r hf hg)
          simpa [Chart.z,Chart.Vgraph,dyad,basisE,hf,hg,Matrix.vecMulVec_apply] using hz
    · have hzero (i:Fin 3):(dyad (basisE i) (basisE i):Mat3 K) r s=0:=by
        by_cases h:r=i <;> by_cases h':s=i <;> simp [dyad,basisE,Matrix.vecMulVec_apply,h,h'] at *
      simpa [Chart.Vgraph,hrs,hzero] using Vbar_off_ratio C hT ha ha1 j r s hrs
  refine ⟨(C.uvec j,x,y),?_⟩
  change Binv*(C.Vgraph (C.uvec j)+x • dyad (basisE f) (basisE f)+y • dyad (basisE g) (basisE g))=_
  rw [←he]
  change Binv*(Bmat*C.tape.V (resSlot j))=_
  rw [←Matrix.mul_assoc,Binv_Bmat,Matrix.one_mul]

theorem Vsource_solo_mem (C:Chart K) (f g:Fin 3):
    C.tape.V (cSlot f)∈(C.Vsource f g).range ∧
    C.tape.V (cSlot g)∈(C.Vsource f g).range:=by
  have hz:C.Vgraph 0=0:=by
    ext r s;fin_cases r <;>fin_cases s <;>
      simp [Chart.Vgraph,Chart.Zform,primaryNative,primaryTri,Params.f,sigma]
  constructor
  · refine ⟨(0,sigma (K:=K) f,0),?_⟩
    change Binv*(C.Vgraph 0+sigma (K:=K) f • dyad (basisE f) (basisE f)+(0:K) • dyad (basisE g) (basisE g))=_
    rw [hz,zero_add,zero_smul,add_zero,←c_Vbar C f]
    change Binv*(Bmat*C.tape.V (cSlot f))=_
    rw [←Matrix.mul_assoc,Binv_Bmat,Matrix.one_mul]
  · refine ⟨(0,0,sigma (K:=K) g),?_⟩
    change Binv*(C.Vgraph 0+(0:K) • dyad (basisE f) (basisE f)+sigma (K:=K) g • dyad (basisE g) (basisE g))=_
    rw [hz,zero_smul,zero_add,zero_add,←c_Vbar C g]
    change Binv*(Bmat*C.tape.V (cSlot g))=_
    rw [←Matrix.mul_assoc,Binv_Bmat,Matrix.one_mul]

theorem Vsource_capacity [IsAlgClosed K] (C:Chart K) (hT:C.tape.BrentExact)
    (f g:Fin 3) (G:Finset Slots)
    (hm:∀i∈G,C.tape.V i∈(C.Vsource f g).range):G.card≤9:=by
  have hs:labelSpan (K:=K) C.tape.V G≤(C.Vsource f g).range:=by
    apply Submodule.span_le.mpr
    rintro M ⟨i,rfl⟩
    exact hm i i.property
  have hr:Module.finrank K (labelSpan (K:=K) C.tape.V G)≤5:=
    (Submodule.finrank_mono hs).trans (Vsource_rank C f g)
  exact literalFiveCapacity_W hT.rotate.rotate (by simp) (by simp) (by simp) (by decide) G hr

#print axioms Vsource_rank
#print axioms Vsource_residual_mem
#print axioms Vsource_solo_mem
#print axioms Vsource_capacity
end M3Weighted233

/-! Canonical source body: Weighted233FiveSpanDual -/

/-! Dual literal five-dimensional graph-plus-two-axes cap. This replaces
the obsolete sharp arbitrary-span-four use in the dense terminal. -/
namespace M3Weighted233
open M3Foundation M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def Chart.Wgraph (C:Chart K) (u:Vec3 K):Mat3 K:=
  fun r s=>if r=s then C.Wform u r else colSign C.P.a s r*u s

def Chart.Wsource (C:Chart K) (f g:Fin 3) : (Vec3 K × K × K)→ₗ[K] Mat3 K where
  toFun x:=Tcol C.P.a*(C.Wgraph x.1+x.2.1 • dyad (basisE f) (basisE f)+x.2.2 • dyad (basisE g) (basisE g))
  map_add' x y:=by
    simp only [Prod.fst_add,Prod.snd_add,add_smul]
    have h:C.Wgraph (x.1+y.1)=C.Wgraph x.1+C.Wgraph y.1:=by
      ext r s
      by_cases hrs:r=s
      · subst s;fin_cases r <;>
          simp [Chart.Wgraph,Chart.Wform,mirrorNative,mirrorTri,Params.g,tau,Pi.add_apply,div_eq_mul_inv] <;> ring
      · simp [Chart.Wgraph,hrs,Pi.add_apply,mul_add]
    rw [h]
    simp only [Matrix.mul_add]
    abel
  map_smul' c x:=by
    have h:C.Wgraph (c • x.1)=c • C.Wgraph x.1:=by
      ext r s
      by_cases hrs:r=s
      · subst s;fin_cases r <;>
          simp [Chart.Wgraph,Chart.Wform,mirrorNative,mirrorTri,Params.g,tau,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv] <;> ring
      · simp [Chart.Wgraph,hrs,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm]
    simp [h,smul_add,smul_smul,Matrix.mul_smul]
    rw [←smul_smul c x.2.1,←smul_smul c x.2.2,←smul_add,←smul_add,Matrix.mul_smul]

theorem Wsource_rank (C:Chart K) (f g:Fin 3):
    Module.finrank K (C.Wsource f g).range≤5:=by
  have he:=LinearMap.finrank_range_le (C.Wsource f g)
  simpa [Module.finrank_prod,Module.finrank_fintype_fun_eq_card] using he

theorem Wsource_residual_mem (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (f g:Fin 3) (hfg:f≠g) (j:Fin 9)
    (hn:∀i,i≠f→i≠g→C.uvec j i≠0):
    C.tape.W (resSlot j)∈(C.Wsource f g).range:=by
  let x:=C.w j f-C.Wform (C.vvec j) f
  let y:=C.w j g-C.Wform (C.vvec j) g
  have he:C.Wbar (resSlot j)=C.Wgraph (C.vvec j)+x • dyad (basisE f) (basisE f)+y • dyad (basisE g) (basisE g):=by
    ext r s
    by_cases hrs:r=s
    · subst s
      by_cases hf:r=f
      · subst r;simp [Chart.w,Chart.Wgraph,dyad,basisE,hfg,x,y,Matrix.vecMulVec_apply] <;>ring
      · by_cases hg:r=g
        · subst r;simp [Chart.w,Chart.Wgraph,dyad,basisE,hfg.symm,x,y,Matrix.vecMulVec_apply] <;>ring
        · have hz:=mirror_own_lift C hT ha ha1 j r (hn r hf hg)
          simpa [Chart.w,Chart.Wgraph,dyad,basisE,hf,hg,Matrix.vecMulVec_apply] using hz
    · have hzero (i:Fin 3):(dyad (basisE i) (basisE i):Mat3 K) r s=0:=by
        by_cases h:r=i <;> by_cases h':s=i <;> simp [dyad,basisE,Matrix.vecMulVec_apply,h,h'] at *
      simpa [Chart.Wgraph,hrs,hzero] using Wbar_off_ratio C hT ha ha1 j r s hrs
  refine ⟨(C.vvec j,x,y),?_⟩
  change Tcol C.P.a*(C.Wgraph (C.vvec j)+x • dyad (basisE f) (basisE f)+y • dyad (basisE g) (basisE g))=_
  rw [←he]
  change Tcol C.P.a*(Lmat C.P.a*C.tape.W (resSlot j))=_
  rw [←Matrix.mul_assoc,Tcol_Lmat C.P.a ha1,Matrix.one_mul]

theorem Wsource_solo_mem (C:Chart K) (ha1:1+C.P.a≠0) (f g:Fin 3):
    C.tape.W (bSlot f)∈(C.Wsource f g).range ∧
    C.tape.W (bSlot g)∈(C.Wsource f g).range:=by
  have hz:C.Wgraph 0=0:=by
    ext r s;fin_cases r <;>fin_cases s <;>
      simp [Chart.Wgraph,Chart.Wform,mirrorNative,mirrorTri,Params.g,tau]
  constructor
  · refine ⟨(0,tau (K:=K) f,0),?_⟩
    change Tcol C.P.a*(C.Wgraph 0+tau (K:=K) f • dyad (basisE f) (basisE f)+(0:K) • dyad (basisE g) (basisE g))=_
    rw [hz,zero_add,zero_smul,add_zero,←b_Wbar C ha1 f]
    change Tcol C.P.a*(Lmat C.P.a*C.tape.W (bSlot f))=_
    rw [←Matrix.mul_assoc,Tcol_Lmat C.P.a ha1,Matrix.one_mul]
  · refine ⟨(0,0,tau (K:=K) g),?_⟩
    change Tcol C.P.a*(C.Wgraph 0+(0:K) • dyad (basisE f) (basisE f)+tau (K:=K) g • dyad (basisE g) (basisE g))=_
    rw [hz,zero_smul,zero_add,zero_add,←b_Wbar C ha1 g]
    change Tcol C.P.a*(Lmat C.P.a*C.tape.W (bSlot g))=_
    rw [←Matrix.mul_assoc,Tcol_Lmat C.P.a ha1,Matrix.one_mul]

theorem Wsource_capacity [IsAlgClosed K] (C:Chart K) (hT:C.tape.BrentExact)
    (f g:Fin 3) (G:Finset Slots)
    (hm:∀i∈G,C.tape.W i∈(C.Wsource f g).range):G.card≤9:=by
  have hs:labelSpan (K:=K) C.tape.W G≤(C.Wsource f g).range:=by
    apply Submodule.span_le.mpr
    rintro M ⟨i,rfl⟩
    exact hm i i.property
  have hr:Module.finrank K (labelSpan (K:=K) C.tape.W G)≤5:=
    (Submodule.finrank_mono hs).trans (Wsource_rank C f g)
  exact literalFiveCapacity_W hT (by simp) (by simp) (by simp) (by decide) G hr

#print axioms Wsource_rank
#print axioms Wsource_residual_mem
#print axioms Wsource_solo_mem
#print axioms Wsource_capacity
end M3Weighted233

/-! Canonical source body: Weighted233FiveCounts -/
/-! Exact two-axis count consequence of ordinary literal span-five
capacity. The labels of the residual group and the two old solo
labels are distinct by the chart index type itself. -/
namespace M3Weighted233
open M3Foundation
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem Vsource_two_axis_count (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (f g:Fin 3) (hfg:f≠g) (R:Finset (Fin 9))
    (hR:∀j∈R,∀i,i≠f→i≠g→C.vvec j i≠0):R.card+2≤9:=by
  classical
  let G:Finset Slots:=R.image resSlot∪{cSlot f,cSlot g}
  have he:Disjoint (R.image resSlot) {cSlot f,cSlot g}:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
    simp [resSlot,cSlot] at hy
  have hc:G.card=R.card+2:=by
    rw [show G=R.image resSlot∪{cSlot f,cSlot g} from rfl,Finset.card_union_of_disjoint he,
      Finset.card_image_of_injective _ (fun i j h=>Sum.inl.inj (Sum.inr.inj h))]
    simp [cSlot,hfg]
  have hm:∀i∈G,C.tape.V i∈(C.Vsource f g).range:=by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
      exact Vsource_residual_mem C hT ha ha1 f g hfg j (hR j hj)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      · exact (Vsource_solo_mem C f g).1
      · exact (Vsource_solo_mem C f g).2
  rw [←hc]
  exact Vsource_capacity C hT f g G hm

theorem Wsource_two_axis_count (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (f g:Fin 3) (hfg:f≠g) (R:Finset (Fin 9))
    (hR:∀j∈R,∀i,i≠f→i≠g→C.uvec j i≠0):R.card+2≤9:=by
  classical
  let G:Finset Slots:=R.image resSlot∪{bSlot f,bSlot g}
  have he:Disjoint (R.image resSlot) {bSlot f,bSlot g}:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
    simp [resSlot,bSlot] at hy
  have hc:G.card=R.card+2:=by
    rw [show G=R.image resSlot∪{bSlot f,bSlot g} from rfl,Finset.card_union_of_disjoint he,
      Finset.card_image_of_injective _ (fun i j h=>Sum.inl.inj (Sum.inr.inj h))]
    simp [bSlot,hfg]
  have hm:∀i∈G,C.tape.W i∈(C.Wsource f g).range:=by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
      exact Wsource_residual_mem C hT ha ha1 f g hfg j (hR j hj)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      · exact (Wsource_solo_mem C ha1 f g).1
      · exact (Wsource_solo_mem C ha1 f g).2
  rw [←hc]
  exact Wsource_capacity C hT f g G hm

#print axioms Vsource_two_axis_count
#print axioms Wsource_two_axis_count
end M3Weighted233

/-! Canonical source body: Weighted233Classification -/

/-! Complete finite selector pattern classification, with pair
classes defined by their shared coordinate zero (even when one
side is a singleton). -/
namespace M3Weighted233
open M3Foundation
open scoped Classical
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem vec_shape_complete (v:Vec3 K) (hn:v≠0):
    denseVec v∨(∃h,singletonVec v h)∨(∃s,missingVec v s):=by
  classical
  by_cases h0:v 0=0 <;>by_cases h1:v 1=0 <;>by_cases h2:v 2=0
  · exfalso;apply hn;funext i;fin_cases i <;>simp [h0,h1,h2]
  · right;left;refine ⟨2,h2,?_⟩;intro i hi;fin_cases i <;>simp_all
  · right;left;refine ⟨1,h1,?_⟩;intro i hi;fin_cases i <;>simp_all
  · right;right;refine ⟨0,h0,?_⟩;intro i hi;fin_cases i <;>simp_all
  · right;left;refine ⟨0,h0,?_⟩;intro i hi;fin_cases i <;>simp_all
  · right;right;refine ⟨1,h1,?_⟩;intro i hi;fin_cases i <;>simp_all
  · right;right;refine ⟨2,h2,?_⟩;intro i hi;fin_cases i <;>simp_all
  · left;intro i;fin_cases i <;>assumption

theorem Chart.pattern_complete (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown) (j:Fin 9):
    C.dense j∨(∃h,C.uStar j h)∨(∃h,C.vStar j h)∨
      (∃s,C.uvec j s=0∧C.vvec j s=0):=by
  have hli:=products_independent C hT ha ha1
  rcases vec_shape_complete (C.uvec j) (uvec_nonzero C hli j) with hd|⟨h,hs⟩|⟨s,hm⟩
  · rcases vec_shape_complete (C.vvec j) (vvec_nonzero C hli j) with hv|⟨k,hk⟩|⟨i,hi⟩
    · exact Or.inl ⟨hd,hv⟩
    · exact Or.inr (Or.inr (Or.inl ⟨k,hd,hk⟩))
    · exact False.elim (hd i (primary_missing C hT ha ha1 j i hi).1)
  · rcases vec_shape_complete (C.vvec j) (vvec_nonzero C hli j) with hv|⟨k,hk⟩|⟨i,hi⟩
    · exact Or.inr (Or.inl ⟨h,hs,hv⟩)
    · exact False.elim (both_singleton_forbidden C hT ha ha1 hOld hNo j h k hs hk)
    · exact Or.inr (Or.inr (Or.inr ⟨i,(primary_missing C hT ha ha1 j i hi).1,hi.1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s,hm.1,(mirror_missing C hT ha ha1 j s hm).1⟩))

noncomputable def Chart.Dset (C:Chart K):Finset (Fin 9):=Finset.univ.filter C.dense
noncomputable def Chart.Uset (C:Chart K) (h:Fin 3):Finset (Fin 9):=Finset.univ.filter (fun j=>C.uStar j h)
noncomputable def Chart.Vset (C:Chart K) (h:Fin 3):Finset (Fin 9):=Finset.univ.filter (fun j=>C.vStar j h)
noncomputable def Chart.Pset (C:Chart K) (h:Fin 3):Finset (Fin 9):=Finset.univ.filter (fun j=>C.uvec j h=0∧C.vvec j h=0)
noncomputable def Chart.Mset (C:Chart K) (h:Fin 3):Finset (Fin 9):=Finset.univ.filter (fun j=>C.matching j h)
noncomputable def Chart.Xset (C:Chart K) (h:Fin 3):Finset (Fin 9):=Finset.univ.filter (fun j=>C.uException j h)
noncomputable def Chart.Yset (C:Chart K) (h:Fin 3):Finset (Fin 9):=Finset.univ.filter (fun j=>C.vException j h)
noncomputable def Chart.Uall (C:Chart K):Finset (Fin 9):=C.Uset 0∪C.Uset 1∪C.Uset 2
noncomputable def Chart.Vall (C:Chart K):Finset (Fin 9):=C.Vset 0∪C.Vset 1∪C.Vset 2
noncomputable def Chart.Pall (C:Chart K):Finset (Fin 9):=C.Pset 0∪C.Pset 1∪C.Pset 2
noncomputable def Chart.Mall (C:Chart K):Finset (Fin 9):=C.Mset 0∪C.Mset 1∪C.Mset 2

theorem mem_three_union {A:Type*} [DecidableEq A] (F:Fin 3→Finset A) (a:A):
    a∈F 0∪F 1∪F 2↔∃j:Fin 3,a∈F j:=by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨j,h⟩
    fin_cases j
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))
    · exact Finset.mem_union.mpr (Or.inr h)

theorem Pset_cap (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (h:Fin 3):(C.Pset h).card≤2:=
  pair_selector_cap C hT ha ha1 h _ (fun j hj=>(Finset.mem_filter.mp hj).2)

theorem Uset_cap (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (h:Fin 3):(C.Uset h).card≤1:=by
  apply Finset.card_le_one.mpr
  intro j hj k hk
  exact uStar_unique_singleton C hT ha ha1 j k h (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2.1

theorem Vset_cap (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (h:Fin 3):(C.Vset h).card≤1:=by
  apply Finset.card_le_one.mpr
  intro j hj k hk
  exact vStar_unique_singleton C hT ha ha1 j k h (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2.2

theorem all_pattern_cover (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown):
    C.Dset∪C.Uall∪C.Vall∪C.Pall=Finset.univ:=by
  ext j
  simp only [Finset.mem_univ,iff_true,Finset.mem_union]
  rcases C.pattern_complete hT ha ha1 hOld hNo j with h|⟨i,hi⟩|⟨i,hi⟩|⟨i,hi⟩
  · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
  · exact Or.inl (Or.inl (Or.inr ((mem_three_union C.Uset j).mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)))
  · exact Or.inl (Or.inr ((mem_three_union C.Vset j).mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩))
  · exact Or.inr ((mem_three_union C.Pset j).mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)

#print axioms vec_shape_complete
#print axioms Chart.pattern_complete
#print axioms Pset_cap
#print axioms Uset_cap
#print axioms Vset_cap
#print axioms all_pattern_cover
end M3Weighted233
