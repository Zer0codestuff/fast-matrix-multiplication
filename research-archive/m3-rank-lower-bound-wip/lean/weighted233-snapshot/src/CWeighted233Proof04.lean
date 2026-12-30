import CWeighted233Proof03
import AtomReciprocity
import NativePointbankMass
import ReleaseAtom
import ExactPlaneEight

/-! Canonical source body: Weighted233PointRowBudget -/
/-! A physical point-column bank and a native row-space bank can
intersect in at most the dimension of that row space. The resulting
dimension lower covers both the rank-one exceptional star and the
two-test common-column star uniqueness argument. -/
namespace M3Weighted233
open M3Foundation M3Native M3Atoms M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem pointRow_inter_rank_le (a:Vec3 K) (ha:a≠0) (R:Submodule K (Vec3 K)):
    Module.finrank K (((pointBank (Q:=Fin 3) a) ⊓ rowOnlyBank R):Submodule K (Mat3 K))≤Module.finrank K R:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp ha
  change a i≠0 at hi
  have he:pointBank (Q:=Fin 3) a ⊓ rowOnlyBank R≤R.map (leftDyadLin a):=by
    intro M hM
    obtain ⟨w,hw⟩:=pointBank_outer_exists a M hM.1
    have hr:M i∈R:=hM.2 i
    rw [hw] at hr
    have hh:Matrix.vecMulVec a w i=a i • w:=by
      funext j;rfl
    rw [hh,Submodule.smul_mem_iff _ hi] at hr
    exact ⟨w,hr,hw.symm⟩
  exact (Submodule.finrank_mono he).trans (Submodule.finrank_map_le _ _)

theorem pointRow_bank_budget (a:Vec3 K) (ha:a≠0)
    (R:Submodule K (Vec3 K)) (Q X:Submodule K (Mat3 K))
    (hQ:Q≤pointBank a) (hQX:Q≤X) (hRX:rowOnlyBank R≤X):
    Module.finrank K Q+2*Module.finrank K R≤Module.finrank K X:=by
  have hI:Q ⊓ rowOnlyBank R≤pointBank a ⊓ rowOnlyBank R:=inf_le_inf hQ le_rfl
  have hInf:Module.finrank K ((Q ⊓ rowOnlyBank R):Submodule K (Mat3 K))≤Module.finrank K R:=
    (Submodule.finrank_mono hI).trans (pointRow_inter_rank_le a ha R)
  have he:=Submodule.finrank_sup_add_finrank_inf_eq Q (rowOnlyBank R)
  have hRow:Module.finrank K (rowOnlyBank (P:=Fin 3) R)=3*Module.finrank K R:=by
    rw [rowOnlyBank_finrank,Fintype.card_fin]
  rw [hRow] at he
  have hX:=Submodule.finrank_mono (sup_le hQX hRX)
  omega

theorem dyad_right_family_independent (a:Vec3 K) (ha:a≠0)
    {J:Type*} (v:J→Vec3 K) (hli:LinearIndependent K v):
    LinearIndependent K (fun j=>dyad a (v j)):=by
  have hinj:Function.Injective (leftDyadLin a):=by
    intro p q he
    obtain ⟨i,hi⟩:=Function.ne_iff.mp ha
    funext j
    apply mul_left_cancel₀ (show a i≠0 from hi)
    exact congrFun (congrFun he i) j
  exact hli.map_injOn (leftDyadLin a) hinj.injOn

theorem dyad_family_pointBank (a:Vec3 K) (v:Vec3 K):dyad a v∈pointBank a:=by
  intro j
  exact Submodule.mem_span_singleton.mpr ⟨v j,by funext i;simp [dyad,Matrix.vecMulVec_apply,mul_comm]⟩

/-- A known independent family of dyads on one column line, together
with the native row-bank, costs its full dimension plus twice the
native row-space dimension. -/
theorem pointRow_family_budget (a:Vec3 K) (ha:a≠0)
    {J:Type*} [Fintype J] (v:J→Vec3 K) (hli:LinearIndependent K v)
    (R:Submodule K (Vec3 K)) (X:Submodule K (Mat3 K))
    (hV:∀j,dyad a (v j)∈X) (hR:rowOnlyBank R≤X):
    Fintype.card J+2*Module.finrank K R≤Module.finrank K X:=by
  let Q:=Submodule.span K (Set.range (fun j=>dyad a (v j)))
  have hQdim:Module.finrank K Q=Fintype.card J:=finrank_span_eq_card (dyad_right_family_independent a ha v hli)
  have hQ:Q≤pointBank a:=by
    apply Submodule.span_le.mpr
    rintro M ⟨j,rfl⟩
    exact dyad_family_pointBank a (v j)
  have hQX:Q≤X:=by
    apply Submodule.span_le.mpr
    rintro M ⟨j,rfl⟩
    exact hV j
  have h:=pointRow_bank_budget a ha R Q X hQ hQX hR
  rwa [hQdim] at h

#print axioms pointRow_inter_rank_le
#print axioms pointRow_bank_budget
#print axioms dyad_right_family_independent
#print axioms pointRow_family_budget
end M3Weighted233

/-! Canonical source body: Weighted233ExteriorBudget -/
/-! Transformed diagonal solos increase the native physical pointbank
dimension independently, with literal axis selectors. No arbitrary
span-four assertion is used. -/
namespace M3Weighted233
open M3Foundation M3Native M3Atoms M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def Chart.qStar (_:Chart K) (h:Fin 3):Vec3 K:=Binv.mulVec (basisE h)
theorem qStar_image (C:Chart K) (h:Fin 3):(Bmat:Mat3 K).mulVec (C.qStar h)=basisE h:=by
  unfold Chart.qStar
  rw [Matrix.mulVec_mulVec,Bmat_Binv,Matrix.one_mulVec]
theorem qStar_ne (C:Chart K) (h:Fin 3):C.qStar h≠0:=by
  intro hz;have he:=qStar_image C h
  rw [hz,Matrix.mulVec_zero] at he
  have hh:=congrFun he.symm h
  simp [basisE] at hh

/-- Literal V-space lower from the native pointbank and all active
outside Csolo diagonal lanes. -/
theorem Vstar_exterior_budget (C:Chart K) (h:Fin 3) (O:Finset (Fin 3))
    (hO:∀i∈O,i≠h) (X:Submodule K (Mat3 K))
    (hpoint:pointBank (Q:=Fin 3) (C.qStar h)≤X)
    (hV:∀i∈O,C.tape.V (cSlot i)∈X):
    3+O.card≤Module.finrank K X:=by
  classical
  let f:X→ₗ[K] ({i // i∈O}→K):={
    toFun:=fun M i=>((Bmat:Mat3 K)*M.val) i.val i.val
    map_add':=by intro M N;funext i;simp [Matrix.mul_add]
    map_smul':=by intro t M;funext i;simp [Matrix.mul_smul,smul_eq_mul]}
  have hf:Function.Surjective f:=by
    intro y
    let x:X:=∑ i:{i // i∈O},(y i/(sigma (K:=K) i.val)) •
      (⟨C.tape.V (cSlot i.val),hV i.val i.property⟩:X)
    refine ⟨x,?_⟩
    funext j
    have hh:∀i:{i // i∈O},
        f (⟨C.tape.V (cSlot i.val),hV i.val i.property⟩:X) j=if i=j then sigma i.val else 0:=by
      intro i
      change C.Vbar (cSlot i.val) j.val j.val=_
      rw [c_Vbar C]
      by_cases hij:i=j
      · subst i;simp [dyad,basisE,Matrix.vecMulVec_apply]
      · have hij':j.val≠i.val:=fun he=>hij (Subtype.ext he.symm)
        simp [dyad,basisE,Matrix.vecMulVec_apply,hij',hij]
    change (f (∑ i:{i // i∈O},(y i/(sigma (K:=K) i.val)) •
      (⟨C.tape.V (cSlot i.val),hV i.val i.property⟩:X))) j=y j
    -- use pointwise evaluation of the two linear maps
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hh]
    simp [mul_ite,sigma_ne_zero,div_mul_cancel₀]
  let P:=pointBank (Q:=Fin 3) (C.qStar h)
  let inc:P→ₗ[K]f.ker:={
    toFun:=fun M=>⟨⟨M.val,hpoint M.property⟩,by
      rw [LinearMap.mem_ker]
      funext i
      obtain ⟨w,hw⟩:=pointBank_outer_exists (C.qStar h) M.val M.property
      change ((Bmat:Mat3 K)*M.val) i.val i.val=0
      rw [hw,Matrix.mul_vecMulVec,qStar_image C h]
      simp [basisE,Matrix.vecMulVec_apply,hO i.val i.property]⟩
    map_add':=by intro M N;apply Subtype.ext;apply Subtype.ext;rfl
    map_smul':=by intro c M;apply Subtype.ext;apply Subtype.ext;rfl}
  have hi:Function.Injective inc:=by
    intro M N he
    apply Subtype.ext
    exact congrArg (fun z:f.ker=>z.val.val) he
  have hd:=LinearMap.finrank_le_finrank_of_injective hi
  change Module.finrank K (pointBank (Q:=Fin 3) (C.qStar h))≤Module.finrank K f.ker at hd
  rw [pointBank_finrank _ (qStar_ne C h),Fintype.card_fin] at hd
  have hr:=LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hr
  omega

#print axioms qStar_image
#print axioms qStar_ne
#print axioms Vstar_exterior_budget
end M3Weighted233

/-! Canonical source body: Weighted233ExteriorBudgetDual -/
/-! Dual exterior diagonal budget. -/
namespace M3Weighted233
open M3Foundation M3Native M3Atoms M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

/-- Literal W-space lower from the native rowpointbank and all active
outside Bsolo diagonal lanes. -/
theorem Wstar_exterior_budget (C:Chart K) (ha1:1+C.P.a≠0) (h:Fin 3) (O:Finset (Fin 3))
    (hO:∀i∈O,i≠h) (X:Submodule K (Mat3 K))
    (hpoint:rowOnlyBank (P:=Fin 3) (K∙basisE h)≤X)
    (hV:∀i∈O,C.tape.W (bSlot i)∈X):
    3+O.card≤Module.finrank K X:=by
  classical
  let f:X→ₗ[K] ({i // i∈O}→K):={
    toFun:=fun M i=>(Lmat C.P.a*M.val) i.val i.val
    map_add':=by intro M N;funext i;simp [Matrix.mul_add]
    map_smul':=by intro t M;funext i;simp [Matrix.mul_smul,smul_eq_mul]}
  have hf:Function.Surjective f:=by
    intro y
    let x:X:=∑ i:{i // i∈O},(y i/(tau (K:=K) i.val)) •
      (⟨C.tape.W (bSlot i.val),hV i.val i.property⟩:X)
    refine ⟨x,?_⟩
    funext j
    have hh:∀i:{i // i∈O},
        f (⟨C.tape.W (bSlot i.val),hV i.val i.property⟩:X) j=if i=j then tau i.val else 0:=by
      intro i
      change C.Wbar (bSlot i.val) j.val j.val=_
      rw [b_Wbar C ha1]
      by_cases hij:i=j
      · subst i;simp [dyad,basisE,Matrix.vecMulVec_apply]
      · have hij':j.val≠i.val:=fun he=>hij (Subtype.ext he.symm)
        simp [dyad,basisE,Matrix.vecMulVec_apply,hij',hij]
    change (f (∑ i:{i // i∈O},(y i/(tau (K:=K) i.val)) •
      (⟨C.tape.W (bSlot i.val),hV i.val i.property⟩:X))) j=y j
    -- use pointwise evaluation of the two linear maps
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hh]
    simp [mul_ite,tau_ne_zero,div_mul_cancel₀]
  let P:=rowOnlyBank (P:=Fin 3) (K∙basisE h)
  let inc:P→ₗ[K]f.ker:={
    toFun:=fun M=>⟨⟨M.val,hpoint M.property⟩,by
      rw [LinearMap.mem_ker]
      funext i
      have hz:∀r:Fin 3,M.val r i.val=0:=by
        intro r
        obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (M.property r)
        have he:=congrFun hc i.val
        simpa [basisE,hO i.val i.property] using he.symm
      change (Lmat C.P.a*M.val) i.val i.val=0
      simp [Matrix.mul_apply,hz]⟩
    map_add':=by intro M N;apply Subtype.ext;apply Subtype.ext;rfl
    map_smul':=by intro c M;apply Subtype.ext;apply Subtype.ext;rfl}
  have hi:Function.Injective inc:=by
    intro M N he
    apply Subtype.ext
    exact congrArg (fun z:f.ker=>z.val.val) he
  have hd:=LinearMap.finrank_le_finrank_of_injective hi
  change Module.finrank K (rowOnlyBank (P:=Fin 3) (K∙basisE h))≤Module.finrank K f.ker at hd
  rw [rowOnlyBank_finrank,Fintype.card_fin,finrank_span_singleton (show (basisE h:Vec3 K)≠0 from by intro hz;have he:=congrFun hz h;simp [basisE] at he),mul_one] at hd
  have hr:=LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hr
  omega

#print axioms Wstar_exterior_budget
end M3Weighted233

/-! Canonical source body: Weighted233NativeBanks -/
/-! Native aggregate physical banks and a genuinely generic union slice.
All literal support unions are handled over an algebraically closed
field; the test-family formulas themselves are all-field. -/
namespace M3Weighted233
open M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem rowBank_le_nativeV {T:Tape} (h:T.BrentExact) (G:Finset I) (E:Submodule K (Mat3 K))
    (hE:supported T G E):rowOnlyBank (rowAggregate E)≤activeV T G:=by
  let tr := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  have hE' : supported T.reverse.rotate G (E.map tr) := by
    rintro C ⟨C',hC',rfl⟩ i hi
    change T.reverse.rotate.gamma C'.transpose i=0
    rw [transpose_gamma]
    exact hE C' hC' i hi
  have hU := columnBank_le_activeU h.reverse.rotate G (E.map tr) hE'
  intro M hM
  have hm:M.transpose∈activeU T.reverse.rotate G:=hU (fun j=>hM j)
  rw [activeU_reverse_rotate] at hm
  obtain ⟨V,hV,hVM⟩:=hm
  have he:V=M:=Matrix.transpose_injective hVM
  exact he ▸ hV

theorem supported_span_family {T:Tape} (G:Finset I) {J:Type*} (A:J→Mat3 K)
    (hA:∀j i,i∉G→T.gamma (A j) i=0):
    supported T G (Submodule.span K (Set.range A)):=by
  intro M hM i hi
  let f:Mat3 K→ₗ[K]K := (LinearMap.proj i).comp T.gammaLin
  have he:Submodule.span K (Set.range A)≤f.ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact hA j i hi
  exact LinearMap.mem_ker.mp (he hM)

theorem rowBank_from_tests {T:Tape} (h:T.BrentExact) (G:Finset I)
    (q:Vec3 K) (hq:q≠0) {J:Type*} (p:J→Vec3 K)
    (hG:∀j i,i∉G→T.gamma (dyad q (p j)) i=0):
    rowOnlyBank (Submodule.span K (Set.range p))≤activeV T G:=by
  let E:=Submodule.span K (Set.range (fun j=>dyad q (p j)))
  have hE:supported T G E:=supported_span_family G _ hG
  have hR:Submodule.span K (Set.range p)≤rowAggregate E:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,hi⟩:=Function.ne_iff.mp hq
    have hm:dyad q (p j)∈E:=Submodule.subset_span ⟨j,rfl⟩
    have hh:dyad q (p j) i∈rowAggregate E:=(test_le_rowOnlyBank E hm) i
    have hrow:dyad q (p j) i=q i •p j:=by funext t;rfl
    rw [hrow,Submodule.smul_mem_iff _ (show q i≠0 from hi)] at hh
    exact hh
  intro M hM
  apply rowBank_le_nativeV h G E hE
  intro j
  exact hR (hM j)

theorem activeV_mem (T:Tape) (G:Finset I) (i:I) (hi:i∈G):T.V i∈activeV T G :=
  Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

theorem native_activeU_mono (T:Tape) {G H:Finset I} (hle:G⊆H):activeU T G≤activeU T H:=by
  apply Submodule.span_le.mpr
  rintro M ⟨j,rfl⟩
  exact activeU_mem T H j (hle j.property)

theorem native_activeV_mono (T:Tape) {G H:Finset I} (hle:G⊆H):activeV T G≤activeV T H:=by
  apply Submodule.span_le.mpr
  rintro M ⟨j,rfl⟩
  exact activeV_mem T H j (hle j.property)

theorem same_col_union_sylvester {T:Tape} (h:T.BrentExact)
    (q p r:Vec3 K) (hq:q≠0):
    let G:=activeSlice T (dyad q p)∪activeSlice T (dyad q r)
    Module.finrank K (activeU T G)+Module.finrank K (activeV T G)≤G.card+3:=by
  classical
  dsimp only
  let G:=activeSlice T (dyad q p)∪activeSlice T (dyad q r)
  let A:Fin 2→Mat3 K:=![dyad q p,dyad q r]
  let E:=Submodule.span K (Set.range A)
  have hE:supported T G E:=by
    apply supported_span_family G A
    intro j i hi
    fin_cases j
    · have hh:i∉activeSlice T (dyad q p):=fun hm=>hi (Finset.mem_union.mpr (Or.inl hm))
      simpa [A,activeSlice] using hh
    · have hh:i∉activeSlice T (dyad q r):=fun hm=>hi (Finset.mem_union.mpr (Or.inr hm))
      simpa [A,activeSlice] using hh
  have hproper:∀i∈G,(coeffForm T E i).ker≠⊤:=by
    intro i hi he
    have hf:=LinearMap.ker_eq_top.mp he
    rcases Finset.mem_union.mp hi with hi|hi
    · have hA:dyad q p∈E:=Submodule.subset_span ⟨0,rfl⟩
      have hh:=congrArg (fun f:E→ₗ[K]K=>f ⟨dyad q p,hA⟩) hf
      exact (Finset.mem_filter.mp hi).2 hh
    · have hA:dyad q r∈E:=Submodule.subset_span ⟨1,rfl⟩
      have hh:=congrArg (fun f:E→ₗ[K]K=>f ⟨dyad q r,hA⟩) hf
      exact (Finset.mem_filter.mp hi).2 hh
  obtain ⟨M,hM⟩:=exists_avoid_finset G (fun i=>(coeffForm T E i).ker) hproper
  have hact:activeSlice T M.val=G:=by
    ext i
    constructor
    · intro hi
      by_contra hn
      exact (Finset.mem_filter.mp hi).2 (hE M.val M.property i hn)
    · intro hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he=>hM i hi (LinearMap.mem_ker.mpr he)⟩
  have hpoint:E≤pointBank q:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact dyad_family_pointBank q p
    · exact dyad_family_pointBank q r
  obtain ⟨w,hw⟩:=pointBank_outer_exists q M.val (hpoint M.property)
  have hSyl:=native_slice_sylvester h M.val
  rw [hact,hw,Fintype.card_fin] at hSyl
  have hr:=outer_rank_le_one q w
  change Module.finrank K (activeU T G)+Module.finrank K (activeV T G)≤G.card+3
  omega

#print axioms rowBank_le_nativeV
#print axioms rowBank_from_tests
#print axioms same_col_union_sylvester
end M3Weighted233

/-! Canonical source body: Weighted233StarNative -/

/-! Exact native rank lower bounds on both sides of any singleton
star. No generic arbitrary dimension-four capacity enters. -/
namespace M3Weighted233
open M3Foundation M3Native M3Atoms M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def Chart.uStarRow (C:Chart K) (j:Fin 9) (h:Fin 3):Vec3 K:=
  fun s=>(1+C.P.a)*C.uvec j h*Hmat C.P.a h s*C.vvec j s
def Chart.vStarCol (C:Chart K) (j:Fin 9) (h:Fin 3):Vec3 K:=
  Binv.mulVec (fun r=>(1+C.P.a)*C.uvec j r*Hmat C.P.a r h*C.vvec j h)

theorem uStar_outer (C:Chart K) (j:Fin 9) (h:Fin 3) (hs:C.uStar j h):
    C.selector j=dyad (C.qStar h) (C.uStarRow j h):=
  testOf_singletonU C _ _ h hs.1
theorem vStar_outer (C:Chart K) (j:Fin 9) (h:Fin 3) (hs:C.vStar j h):
    C.selector j=dyad (C.vStarCol j h) (basisE h):=
  testOf_singletonV C _ _ h hs.2

theorem uStarRow_ne (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.uStar j h):
    C.uStarRow j h≠0:=by
  intro hz;apply selector_nonzero C hT ha ha1 j
  rw [uStar_outer C j h hs,hz];simp [dyad]
theorem vStarCol_ne (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.vStar j h):
    C.vStarCol j h≠0:=by
  intro hz;apply selector_nonzero C hT ha ha1 j
  rw [vStar_outer C j h hs,hz];simp [dyad]

theorem uStar_Vpoint (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.uStar j h):
    pointBank (Q:=Fin 3) (C.qStar h)≤activeU C.tape.rotate (C.actA j):=by
  have hh:=pointBank_le_activeU hT.rotate (C.qStar h) (C.uStarRow j h) (uStarRow_ne C hT ha ha1 j h hs)
  change pointBank (Q:=Fin 3) (C.qStar h)≤activeU C.tape.rotate (activeSlice C.tape.rotate (dyad (C.qStar h) (C.uStarRow j h))) at hh
  rw [←uStar_outer C j h hs] at hh
  exact hh

theorem vStar_Vpoint (C:Chart K) (hT:C.tape.BrentExact)
    (j:Fin 9) (h:Fin 3) (hs:C.vStar j h):
    pointBank (Q:=Fin 3) (C.vStarCol j h)≤activeU C.tape.rotate (C.actA j):=by
  have hh:=pointBank_le_activeU hT.rotate (C.vStarCol j h) (basisE h) (cv_row_ne h)
  change pointBank (Q:=Fin 3) (C.vStarCol j h)≤activeU C.tape.rotate (activeSlice C.tape.rotate (dyad (C.vStarCol j h) (basisE h))) at hh
  rw [←vStar_outer C j h hs] at hh
  exact hh

theorem native_rowbank_single_test {I:Type*} [Fintype I] [DecidableEq I]
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hT:T.BrentExact)
    (q p:Vec3 K) (hq:q≠0):
    rowOnlyBank (P:=Fin 3) (K∙p)≤activeV T (activeSlice T (dyad q p)):=by
  have h := pointBank_le_activeU hT.reverse.rotate p q hq
  rw [activeSlice_reverse_rotate_outer,activeU_reverse_rotate] at h
  intro M hM
  have hm:M.transpose∈pointBank p:=hM
  obtain ⟨N,hN,he⟩:=h hm
  have hn:N=M:=Matrix.transpose_injective he
  exact hn ▸ hN

theorem uStar_Wrow (C:Chart K) (hT:C.tape.BrentExact)
    (j:Fin 9) (h:Fin 3) (hs:C.uStar j h):
    rowOnlyBank (P:=Fin 3) (K∙C.uStarRow j h)≤activeV C.tape.rotate (C.actA j):=by
  have hh:=native_rowbank_single_test hT.rotate (C.qStar h) (C.uStarRow j h) (qStar_ne C h)
  rw [←uStar_outer C j h hs] at hh
  exact hh

theorem vStar_Wrow (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.vStar j h):
    rowOnlyBank (P:=Fin 3) (K∙basisE h)≤activeV C.tape.rotate (C.actA j):=by
  have hh:=native_rowbank_single_test hT.rotate (C.vStarCol j h) (basisE h)
    (vStarCol_ne C hT ha ha1 j h hs)
  rw [←vStar_outer C j h hs] at hh
  exact hh

theorem uStar_Vrank (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.uStar j h):
    3+(C.Uoutside j h).card≤Module.finrank K (activeU C.tape.rotate (C.actA j)):=by
  classical
  apply Vstar_exterior_budget C h (C.Uoutside j h) _ _ _ _
  · intro i hi;exact (Finset.mem_filter.mp hi).2.1
  · exact uStar_Vpoint C hT ha ha1 j h hs
  · intro i hi
    exact activeU_mem C.tape.rotate (C.actA j) (cSlot i) ( (actA_csolo C ha1 j i).mpr ⟨hs.2 i,(Finset.mem_filter.mp hi).2.2⟩)

theorem vStar_Wrank (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.vStar j h):
    3+(C.Voutside j h).card≤Module.finrank K (activeV C.tape.rotate (C.actA j)):=by
  classical
  apply Wstar_exterior_budget C ha1 h (C.Voutside j h) _ _ _ _
  · intro i hi;exact (Finset.mem_filter.mp hi).2.1
  · exact vStar_Wrow C hT ha ha1 j h hs
  · intro i hi
    exact activeV_mem C.tape.rotate (C.actA j) (bSlot i) ( (actA_bsolo C ha1 j i).mpr ⟨hs.1 i,(Finset.mem_filter.mp hi).2.2⟩)

/-- Two old triangle companions yield rank at least four on the
other held bank; the whole actual triple yields rank at least five. -/
theorem uStar_Wbudget (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.uStar j h)
    (X:Submodule K (Mat3 K)) (R:Submodule K (Vec3 K))
    (hX:activeV C.tape.rotate (C.actA j)≤X) (hR:rowOnlyBank (P:=Fin 3) R≤X):
    2+2*Module.finrank K R≤Module.finrank K X ∧
    (C.P.g (C.vvec j) h≠0→3+2*Module.finrank K R≤Module.finrank K X):=by
  have h1:C.P.triH (bwFirst h)=h:=by fin_cases h <;>rfl
  have h2:C.P.triH (bwSecond h)=h:=by fin_cases h <;>rfl
  have hfirst:triSlot (bwFirst h)∈C.actA j:=(actA_tri C ha ha1 j _).mpr ⟨by rw [h1];exact hs.1.1,hs.2 _⟩
  have hsecond:triSlot (bwSecond h)∈C.actA j:=(actA_tri C ha ha1 j _).mpr ⟨by rw [h2];exact hs.1.1,hs.2 _⟩
  have hA:=bw_axes C h
  have hF:dyad ((Tcol C.P.a).col h) (C.bwRows h 0)∈X:=by
    rw [←hA.1];exact hX (activeV_mem C.tape.rotate _ _ hfirst)
  have hS:dyad ((Tcol C.P.a).col h) (C.bwRows h 1)∈X:=by
    rw [←hA.2.1];exact hX (activeV_mem C.tape.rotate _ _ hsecond)
  constructor
  · have hh:=pointRow_family_budget ((Tcol C.P.a).col h) (bw_col_ne C h)
      (![C.bwRows h 0,C.bwRows h 1]:Fin 2→Vec3 K)
      (firstTwo_independent _ (bwRows_independent C h)) R X
      (by intro i;fin_cases i;exact hF;exact hS) hR
    simpa using hh
  · intro hn
    have hthird:bSlot h∈C.actA j:=(actA_bsolo C ha1 j h).mpr ⟨hs.1.1,hn⟩
    have hT':dyad ((Tcol C.P.a).col h) (C.bwRows h 2)∈X:=by
      rw [←hA.2.2];exact hX (activeV_mem C.tape.rotate _ _ hthird)
    have hh:=pointRow_family_budget ((Tcol C.P.a).col h) (bw_col_ne C h) (C.bwRows h)
      (bwRows_independent C h) R X (by intro i;fin_cases i;exact hF;exact hS;exact hT') hR
    simpa using hh

theorem uStar_Wrank (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.uStar j h):
    4≤Module.finrank K (activeV C.tape.rotate (C.actA j)) ∧
    (C.P.g (C.vvec j) h≠0→5≤Module.finrank K (activeV C.tape.rotate (C.actA j))):=by
  have hh:=uStar_Wbudget C hT ha ha1 j h hs _ (K∙C.uStarRow j h) le_rfl (uStar_Wrow C hT j h hs)
  rw [finrank_span_singleton (uStarRow_ne C hT ha ha1 j h hs)] at hh
  exact ⟨by simpa using hh.1, fun hn=>by simpa using hh.2 hn⟩

#print axioms uStar_outer
#print axioms vStar_outer
#print axioms native_rowbank_single_test
#print axioms uStar_Vrank
#print axioms vStar_Wrank
#print axioms uStar_Wbudget
#print axioms uStar_Wrank
end M3Weighted233

/-! Canonical source body: Weighted233StarNativeDual -/

namespace M3Weighted233
open M3Foundation M3Native M3Atoms M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem vStar_Vbudget (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.vStar j h)
    (X:Submodule K (Mat3 K)) (R:Submodule K (Vec3 K))
    (hX:activeU C.tape.rotate (C.actA j)≤X) (hR:columnBank (Q:=Fin 3) R≤X):
    2+2*Module.finrank K R≤Module.finrank K X ∧
    (C.P.f (C.uvec j) h≠0→3+2*Module.finrank K R≤Module.finrank K X):=by
  let tr := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  let Y:=X.map tr
  have hdim:Module.finrank K X=Module.finrank K Y:=
    (Submodule.equivMapOfInjective tr (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective X).finrank_eq
  have hRy:rowOnlyBank (P:=Fin 3) R≤Y:=by
    intro M hM
    have hm:M.transpose∈columnBank R:=hM
    exact ⟨M.transpose,hR hm,by simp [tr]⟩
  have h1:C.P.triI (cvFirst h)=h:=by fin_cases h <;>rfl
  have h2:C.P.triI (cvSecond h)=h:=by fin_cases h <;>rfl
  have hfirst:triSlot (cvFirst h)∈C.actA j:=(actA_tri C ha ha1 j _).mpr ⟨hs.1 _,by rw [h1];exact hs.2.1⟩
  have hsecond:triSlot (cvSecond h)∈C.actA j:=(actA_tri C ha ha1 j _).mpr ⟨hs.1 _,by rw [h2];exact hs.2.1⟩
  have hA:=cv_axes C h
  have hF:dyad (basisE h) (C.cvCols h 0)∈Y:=by
    refine ⟨C.tape.V (triSlot (cvFirst h)),hX (activeU_mem C.tape.rotate _ _ hfirst),?_⟩
    change (C.tape.V (triSlot (cvFirst h))).transpose=_
    rw [hA.1];simp [dyad,Matrix.transpose_vecMulVec]
  have hS:dyad (basisE h) (C.cvCols h 1)∈Y:=by
    refine ⟨C.tape.V (triSlot (cvSecond h)),hX (activeU_mem C.tape.rotate _ _ hsecond),?_⟩
    change (C.tape.V (triSlot (cvSecond h))).transpose=_
    rw [hA.2.1];simp [dyad,Matrix.transpose_vecMulVec]
  rw [hdim]
  constructor
  · have hh:=pointRow_family_budget (basisE h) (cv_row_ne h)
      (![C.cvCols h 0,C.cvCols h 1]:Fin 2→Vec3 K)
      (firstTwo_independent _ (cvCols_independent C h)) R Y
      (by intro i;fin_cases i;exact hF;exact hS) hRy
    simpa using hh
  · intro hn
    have hthird:cSlot h∈C.actA j:=(actA_csolo C ha1 j h).mpr ⟨hs.2.1,hn⟩
    have hT':dyad (basisE h) (C.cvCols h 2)∈Y:=by
      refine ⟨C.tape.V (cSlot h),hX (activeU_mem C.tape.rotate _ _ hthird),?_⟩
      change (C.tape.V (cSlot h)).transpose=_
      rw [hA.2.2];simp [dyad,Matrix.transpose_vecMulVec]
    have hh:=pointRow_family_budget (basisE h) (cv_row_ne h) (C.cvCols h)
      (cvCols_independent C h) R Y (by intro i;fin_cases i;exact hF;exact hS;exact hT') hRy
    simpa using hh

theorem vStar_Vrank (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.vStar j h):
    4≤Module.finrank K (activeU C.tape.rotate (C.actA j)) ∧
    (C.P.f (C.uvec j) h≠0→5≤Module.finrank K (activeU C.tape.rotate (C.actA j))):=by
  have hh:=vStar_Vbudget C hT ha ha1 j h hs _ (K∙C.vStarCol j h) le_rfl (vStar_Vpoint C hT j h hs)
  rw [finrank_span_singleton (vStarCol_ne C hT ha ha1 j h hs)] at hh
  exact ⟨by have hh1:=hh.1;omega,fun hn=>by have hh2:=hh.2 hn;omega⟩

theorem activeU_fullpoint_cap5 {I:Type*} [Fintype I] [DecidableEq I]
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hT:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (q:Vec3 K) (hq:q≠0) (hB:pointBank (Q:=Fin 3) q≤activeU T G)
    (h4:Module.finrank K (activeU T G)≤4):G.card≤5:=by
  let tr:Mat3 K→ₗ[K]Mat3 K:=(Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  let X:Submodule K (Mat3 K):=(activeU T G).map tr
  have hX:rowOnlyBank (P:=Fin 3) (K∙q)≤X:=by
    intro M hM
    have hh:M.transpose∈pointBank q:=hM
    exact ⟨M.transpose,hB hh,by simp [tr]⟩
  have he:Module.finrank K (activeU T G)=Module.finrank K X:=
    (Submodule.equivMapOfInjective tr (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective (activeU T G)).finrank_eq
  apply exact_fullrow_four_capacity hT.reverse.rotate hI q hq X hX (he.symm.trans_le h4) G
  intro i hi;exact ⟨T.U i,activeU_mem T G i hi,rfl⟩

theorem uStar_omitted_exception (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.uStar j h)
    (hz:C.P.g (C.vvec j) h=0):
    (C.actA j).card=5 ∧ (C.Uoutside j h).card=1 ∧
      Module.finrank K (activeV C.tape.rotate (C.actA j))=4 ∧
      Module.finrank K (activeU C.tape.rotate (C.actA j))=4 ∧
      ((h=1∧C.P.e=0)∨(h=2∧C.P.d=0)):=by
  classical
  have hc:=uStar_support_count C hT ha ha1 j h hs
  rw [if_pos hz] at hc
  have hL:=uStar_Vrank C hT ha ha1 j h hs
  have hR:4≤Module.finrank K (activeV C.tape.rotate (C.actA j)):=(uStar_Wrank C hT ha ha1 j h hs).1
  have hS:=native_slice_sylvester hT.rotate (C.selector j)
  change Module.finrank K (activeU C.tape.rotate (C.actA j))+Module.finrank K (activeV C.tape.rotate (C.actA j)) ≤
    (C.actA j).card+3*Module.finrank K (C.selector j).mulVecLin.range at hS
  have hr:Module.finrank K (C.selector j).mulVecLin.range≤1:=by rw [uStar_outer C j h hs];exact outer_rank_le_one _ _
  have hW:Module.finrank K (activeV C.tape.rotate (C.actA j))=4:=by omega
  have hcap:=exact_fullrow_four_capacity hT.rotate (by decide)
    (C.uStarRow j h) (uStarRow_ne C hT ha ha1 j h hs) _ (uStar_Wrow C hT j h hs)
    (by omega) (C.actA j) (fun i hi=>activeV_mem C.tape.rotate _ i hi)
  have hex:=Uoutside_small_exception C ha j h hs (by omega)
  have hzero:0∈C.Uoutside j h:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,f_zero_single_nz C.P ha _ _ hs.1⟩
    rcases hex with ⟨hh,_⟩|⟨hh,_⟩ <;>rw [hh] <;>decide
  have hpos:(C.Uoutside j h).card≥1:=Finset.card_pos.mpr ⟨_,hzero⟩
  exact ⟨by omega,by omega,hW,by omega,hex⟩

theorem vStar_omitted_exception (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) (hs:C.vStar j h)
    (hz:C.P.f (C.uvec j) h=0):
    (C.actA j).card=5 ∧ (C.Voutside j h).card=1 ∧
      Module.finrank K (activeU C.tape.rotate (C.actA j))=4 ∧
      Module.finrank K (activeV C.tape.rotate (C.actA j))=4 ∧
      ((h=1∧C.P.c=0)∨(h=2∧C.P.b=0)):=by
  classical
  have hc:=vStar_support_count C hT ha ha1 j h hs
  rw [if_pos hz] at hc
  have hR:=vStar_Wrank C hT ha ha1 j h hs
  have hL:4≤Module.finrank K (activeU C.tape.rotate (C.actA j)):=(vStar_Vrank C hT ha ha1 j h hs).1
  have hS:=native_slice_sylvester hT.rotate (C.selector j)
  change Module.finrank K (activeU C.tape.rotate (C.actA j))+Module.finrank K (activeV C.tape.rotate (C.actA j)) ≤
    (C.actA j).card+3*Module.finrank K (C.selector j).mulVecLin.range at hS
  have hr:Module.finrank K (C.selector j).mulVecLin.range≤1:=by rw [vStar_outer C j h hs];exact outer_rank_le_one _ _
  have hV:Module.finrank K (activeU C.tape.rotate (C.actA j))=4:=by omega
  have hcap:=activeU_fullpoint_cap5 hT.rotate (by decide) (C.actA j)
    (C.vStarCol j h) (vStarCol_ne C hT ha ha1 j h hs) (vStar_Vpoint C hT j h hs) (by omega)
  have hex:=Voutside_small_exception C ha j h hs (by omega)
  have hzero:0∈C.Voutside j h:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,g_zero_single_nz C.P ha _ _ hs.2⟩
    rcases hex with ⟨hh,_⟩|⟨hh,_⟩ <;>rw [hh] <;>decide
  have hpos:(C.Voutside j h).card≥1:=Finset.card_pos.mpr ⟨_,hzero⟩
  exact ⟨by omega,by omega,hV,by omega,hex⟩

#print axioms vStar_Vbudget
#print axioms vStar_Vrank
#print axioms activeU_fullpoint_cap5
#print axioms uStar_omitted_exception
#print axioms vStar_omitted_exception
end M3Weighted233

/-! Canonical source body: Weighted233SupportFivePair -/
/-! An active support-five rank-one test cannot contain two
proportional factors in either held bank: exact two-label exchange
would give support four. This is independent of maximality. -/
namespace M3Weighted233
open M3Foundation M3Native M3Atoms M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem supportFive_pair_exchange_forbidden {T:Tape} (hT:T.BrentExact)
    (hI:Fintype.card I≤21) (q p:Vec3 K) (hq:q≠0) (hp:p≠0)
    (i j:I) (hne:i≠j)
    (h5:(activeSlice T (dyad q p)).card=5)
    (hi:i∈activeSlice T (dyad q p)) (hj:j∈activeSlice T (dyad q p))
    (X Y:Mat3 K)
    (hpair:∀ a b c d,
      T.gamma (dyad q p) i*(T.U i a b*T.V i c d)+
      T.gamma (dyad q p) j*(T.U j a b*T.V j c d)=X a b*Y c d):
    False:=by
  classical
  let A:=dyad q p
  let G:=activeSlice T A
  let b:=T.gamma A
  let w:I→K:=Pi.single i (b i)+Pi.single j (b j)
  have hbi:b i≠0:=(Finset.mem_filter.mp hi).2
  have hbj:b j≠0:=(Finset.mem_filter.mp hj).2
  have hwi:w i=b i:=by simp [w,hne]
  have hwj:w j=b j:=by simp [w,hne.symm]
  have hx:∀ a b' c d,∑ k,w k*(T.U k a b'*T.V k c d)=X a b'*Y c d:=by
    intro a b' c d
    simp only [w,Pi.add_apply,add_mul,Finset.sum_add_distrib,Pi.single_apply]
    simp
    exact hpair a b' c d
  let S:=T.exchange i w X Y
  have hS:S.BrentExact:=hT.exchange i w X Y (hwi.symm ▸ hbi) hx
  have hact:activeSlice S A=G.erase j:=by
    ext k
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [show S.gamma A k=(if k=i then (w i)⁻¹*b i else b k-(w k/w i)*b i) from gamma_exchange_formula T i w X Y A k]
    change _↔k∈G.erase j
    rw [Finset.mem_erase]
    rw [show (k∈G)↔b k≠0 from by simp [G,activeSlice,b]]
    by_cases hki:k=i
    · subst k
      simp [hwi,hbi,hne]
    · by_cases hkj:k=j
      · subst k
        simp [hki,hwj,hwi,hbi] <;>field_simp [hbi]
      · have hwk:w k=0:=by simp [w,hki,hkj]
        simp [hki,hkj,hwk]
  have h4:(activeSlice S A).card=4:=by
    rw [hact,Finset.card_erase_of_mem hj]
    change (activeSlice T A).card-1=4
    rw [h5]
  exact exact_noSupportFour hS hI q p hq hp h4

theorem supportFive_propV_forbidden {T:Tape} (hT:T.BrentExact)
    (hI:Fintype.card I≤21) (q p:Vec3 K) (hq:q≠0) (hp:p≠0)
    (i j:I) (hne:i≠j)
    (h5:(activeSlice T (dyad q p)).card=5)
    (hi:i∈activeSlice T (dyad q p)) (hj:j∈activeSlice T (dyad q p))
    (c:K) (hV:T.V j=c • T.V i):False:=by
  apply supportFive_pair_exchange_forbidden hT hI q p hq hp i j hne h5 hi hj
    (T.gamma (dyad q p) i • T.U i + (c*T.gamma (dyad q p) j) • T.U j) (T.V i)
  intro a b d e
  rw [hV]
  simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;>ring

theorem supportFive_propU_forbidden {T:Tape} (hT:T.BrentExact)
    (hI:Fintype.card I≤21) (q p:Vec3 K) (hq:q≠0) (hp:p≠0)
    (i j:I) (hne:i≠j)
    (h5:(activeSlice T (dyad q p)).card=5)
    (hi:i∈activeSlice T (dyad q p)) (hj:j∈activeSlice T (dyad q p))
    (c:K) (hU:T.U j=c • T.U i):False:=by
  apply supportFive_pair_exchange_forbidden hT hI q p hq hp i j hne h5 hi hj
    (T.U i) (T.gamma (dyad q p) i • T.V i + (c*T.gamma (dyad q p) j) • T.V j)
  intro a b d e
  rw [hU]
  simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;>ring

#print axioms supportFive_pair_exchange_forbidden
#print axioms supportFive_propV_forbidden
#print axioms supportFive_propU_forbidden
end M3Weighted233

/-! Canonical source body: Weighted233ExceptionalProjection -/

/-! A vanished outside diagonal coordinate of an exceptional star
would force proportionality of two old active held factors, and
hence a forbidden support-four exchange. -/
namespace M3Weighted233
open M3Foundation M3Native M3Atoms M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem uStar_bcoef_zero (C:Chart K) (j:Fin 9) (h:Fin 3) (hs:C.uStar j h)
    (hz:C.P.g (C.vvec j) h=0):∀ l,C.tape.alpha (C.selector j) (bSlot l)=0:=by
  intro l
  rw [b_selector_alpha]
  by_cases he:l=h
  · subst l;rw [hz,mul_zero]
  · rw [hs.1.2 l he, mul_zero,zero_mul]

theorem vStar_ccoef_zero (C:Chart K) (j:Fin 9) (h:Fin 3) (hs:C.vStar j h)
    (hz:C.P.f (C.uvec j) h=0):∀ l,C.tape.alpha (C.selector j) (cSlot l)=0:=by
  intro l
  rw [c_selector_alpha]
  by_cases he:l=h
  · subst l;rw [hz,mul_zero]
  · rw [hs.2.2 l he,mul_zero,zero_mul]

theorem exceptionalU_z0 (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3)
    (hs:C.uStar j h) (hz:C.P.g (C.vvec j) h=0):C.z j 0≠0:=by
  classical
  intro hz0
  have hex:=uStar_omitted_exception C hT ha ha1 j h hs hz
  have hnot:h≠0:=by rcases hex.2.2.2.2 with ⟨he,_⟩|⟨he,_⟩ <;>rw [he] <;>decide
  let l:Fin 6:=if h=1 then 3 else 1
  have htriH:C.P.triH l=h:=by
    rcases hex.2.2.2.2 with ⟨he,_⟩|⟨he,_⟩ <;>simp [l,he,Params.triH]
  have htriI:C.P.triI l=0:=by
    rcases hex.2.2.2.2 with ⟨he,_⟩|⟨he,_⟩ <;>simp [l,he,Params.triI]
  let A:=C.selector j
  let i:Slots:=triSlot l
  let k:Slots:=cSlot 0
  let b:=C.tape.alpha A
  have hi:i∈C.actA j:=(actA_tri C ha ha1 j l).mpr ⟨by rw [htriH];exact hs.1.1,hs.2 _⟩
  have hk:k∈C.actA j:=(actA_csolo C ha1 j 0).mpr ⟨hs.2 _,f_zero_single_nz C.P ha _ _ hs.1⟩
  have hbi:b i≠0:=(Finset.mem_filter.mp hi).2
  have hbk:b k≠0:=(Finset.mem_filter.mp hk).2
  have hV0:C.Vbar i 0 0=1:=by
    change C.Vbar (triSlot l) 0 0=1
    rw [tri_Vbar]
    rcases hex.2.2.2.2 with ⟨he,_⟩|⟨he,_⟩ <;>simp [l,he,dyad,Matrix.vecMulVec_apply,Params.triVColBar,Params.triI,basisE]
  have hV1:C.Vbar k 0 0=1:=by
    change C.Vbar (cSlot 0) 0 0=1
    rw [c_Vbar];simp [dyad,Matrix.vecMulVec_apply,sigma,basisE]
  have hother:∀x:Slots,x∉({i,k}:Finset Slots)→b x*C.Vbar x 0 0=0:=by
    intro x hx
    rcases x with x|x
    · change C.tape.alpha A (triSlot x)*C.Vbar (triSlot x) 0 0=0
      rw [tri_selector_alpha,tri_Vbar]
      have hxl:x≠l:=fun he=>hx (by simp [i,he])
      by_cases hh:C.P.triH x=h
      · rcases hex.2.2.2.2 with ⟨he,_⟩|⟨he,_⟩ <;>fin_cases x <;>simp [l,he,Params.triH,Params.triI,Params.triVColBar,dyad,basisE,Matrix.vecMulVec_apply] at hxl hh ⊢
      · rw [hs.1.2 _ hh] <;>ring
    · rcases x with x|x
      · change C.tape.alpha (C.selector j) (resSlot x)*C.z x 0=0
        rw [selector_coeff C hT ha ha1]
        by_cases he:x=j <;>simp [he,hz0]
      · rcases x with x|x
        · change C.tape.alpha (C.selector j) (bSlot x)*C.Vbar (bSlot x) 0 0=0
          rw [uStar_bcoef_zero C j h hs hz x,zero_mul]
        · change C.tape.alpha (C.selector j) (cSlot x)*C.Vbar (cSlot x) 0 0=0
          have hnx:x≠0:=fun he=>hx (by simp [k,he])
          rw [c_Vbar];simp [dyad,Matrix.vecMulVec_apply,basisE,hnx,Ne.symm hnx]
  have he:∀ r s:Fin 3,b i*C.tape.W i r s+b k*C.tape.W k r s=0:=by
    intro r s
    have hh:=transformed_native_slice hT A Bmat (1:Mat3 K) 0 0 r s
    change (∑ x:Slots,b x*C.Vbar x 0 0*((1:Mat3 K)*C.tape.W x) r s)=_ at hh
    simp only [Matrix.one_mul] at hh
    rw [show A=dyad (C.qStar h) (C.uStarRow j h) from uStar_outer C j h hs,dyad,Matrix.mul_vecMulVec,qStar_image C h] at hh
    have hn:(Matrix.vecMulVec (basisE h) (C.uStarRow j h)) 0 s=0:=by simp [basisE,Matrix.vecMulVec_apply,Ne.symm hnot]
    rw [hn,mul_zero] at hh
    have hsum: (∑ x∈({i,k}:Finset Slots),b x*C.Vbar x 0 0*C.tape.W x r s)=0:=by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun x _ hx=>by rw [hother x hx,zero_mul])]
      exact hh
    rw [Finset.sum_insert (by simp [i,k]),Finset.sum_singleton,hV0,hV1,mul_one,mul_one] at hsum
    exact hsum
  have hprop:C.tape.W k=(-b i/b k) • C.tape.W i:=by
    ext r s
    rw [Matrix.smul_apply,smul_eq_mul]
    apply mul_left_cancel₀ hbk
    rw [←mul_assoc]
    have hn:b k*(-b i/b k)=-b i:=by field_simp [hbk]
    rw [hn]
    linear_combination he r s
  apply supportFive_propV_forbidden hT.rotate (by decide) (C.qStar h) (C.uStarRow j h)
    (qStar_ne C h) (uStarRow_ne C hT ha ha1 j h hs) i k (by simp [i,k])
  · rw [←uStar_outer C j h hs];exact hex.1
  · rw [←uStar_outer C j h hs];exact hi
  · rw [←uStar_outer C j h hs];exact hk
  · exact hprop

#print axioms uStar_bcoef_zero
#print axioms vStar_ccoef_zero
#print axioms exceptionalU_z0
end M3Weighted233
