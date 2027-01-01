import OddColoopBasePack

/-! Exact source body: OddColoopPureRow.lean -/

/-! If the old-empty coloop selector has an original-axis row,
one whole C station and the B station sharing its AB row are
annihilated. The remaining support is at most four labels. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oddAB_A666 (j:Fin 2):Fin 21:=if j=0 then 0 else 2
def oddAC_C666 (j:Fin 2):Fin 21:=if j=0 then 3 else 1
def oddBC_C666 (j:Fin 2):Fin 21:=if j=0 then 5 else 4

theorem coloop_C_axis_kill666 (R:NormalOdd666 K) (i:OddN) (A:ColoopSelector666 R.T i)
    (j:Fin 2) (hp:wRow R.T (basisE 2) i∈K∙(basisE (oppositeAxis j):V)):
    ∀k∈oddSetsC j,R.T.alpha A.test k=0:=by
  intro k hk
  let q:V:=(R.T.V i).mulVec (basisE 2)
  let p:V:=wRow R.T (basisE 2) i
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hp
  obtain ⟨v,hv⟩:=pointBank_outer_exists (basisE (oldAxis j)) (R.T.U k) (R.oldC_U_point666 j k hk)
  have he:dotProduct p (basisE (oldAxis j))=0:=by
    change dotProduct (wRow R.T (basisE 2) i) (basisE (oldAxis j))=0
    rw [←hc,smul_dotProduct]
    have hh:dotProduct (basisE (oppositeAxis j):V) (basisE (oldAxis j))=0:=by fin_cases j <;> simp [basisE,dotProduct,oldAxis,oppositeAxis]
    rw [hh,smul_zero]
  rw [A.outer,M3Twin.alpha_outer_eval,hv,Matrix.vecMulVec_mulVec,dotProduct_smul]
  change dotProduct (wRow R.T (basisE 2) i) (basisE (oldAxis j))*dotProduct v q=0
  rw [he,zero_mul]

set_option maxHeartbeats 1300000 in
theorem coloop_Bsolo_axis_kill666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (i:OddN) (hi:i.val∈oldEmpty666 R.T) (A:ColoopSelector666 R.T i)
    (j:Fin 2) (hp:wRow R.T (basisE 2) i∈K∙(basisE (oppositeAxis j):V)):
    R.T.alpha A.test (oddBsolo666 (flipOld666 j))=0:=by
  classical
  let T:=R.T
  let k:=flipOld666 j
  let l:=oddAB_A666 j
  let s:=oddBsolo666 k
  let J:=oddSetsB k
  have hl:l∈J:=by fin_cases j <;> decide
  have hs:s∈J:=by fin_cases j <;> decide
  have hls:l≠s:=by fin_cases j <;> decide
  have hlA:l∈oddSetsA j:=by fin_cases j <;> decide
  have hlAB:l∈oddAB666:=by fin_cases j <;> decide
  let B:M:=Matrix.vecMulVec (basisE (oldAxis k)) (basisE (oppositeAxis k))
  let q:V:=(T.V i).mulVec (basisE 2)
  let p:V:=wRow T (basisE 2) i
  let X:M:=Matrix.vecMulVec (basisE (oldAxis k)) (basisE (oppositeAxis j))
  have hWcol:T.W l∈pointBank (basisE (oldAxis k)):=by
    have hh:=rankOne_support3_bank R.exact.rotate.rotate (basisE (oldAxis k)) (basisE (oppositeAxis k))
      (oddBasisNZ _) (oddBasisNZ _) (by simp) (R.B3 k)
    rw [R.Beq] at hh
    exact hh ▸ activeU_mem T.rotate.rotate J l hl
  have hWrow:(T.W l).transpose∈pointBank (basisE (oppositeAxis j)):=rankOne_support3_transpose_bank
    R.exact.rotate (basisE (oldAxis j)) (basisE (oppositeAxis j)) (oddBasisNZ _) (oddBasisNZ _)
    (by simp) (R.A3 j) l (by rw [R.Aeq];exact hlA)
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp
    (in_two_pointBanks (basisE (oldAxis k)) (basisE (oppositeAxis j)) (oddBasisNZ _) (T.W l) hWcol hWrow)
  have hd0:d≠0:=by
    intro hz
    exact minimal_U_nonzero (exact_minimal21 R.exact.rotate.rotate (by simp)) l (by change T.W l=0;rw [←hd,hz,zero_smul])
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hp
  have hBA:B*A.test∈K∙X:=by
    rw [A.outer,←hc,Matrix.vecMulVec_mul_vecMulVec]
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c*dotProduct (basisE (oppositeAxis k)) q,?_⟩
    ext x y
    simp [B,X,Matrix.vecMulVec_apply,dotProduct] <;> ring
  have hX:X∈K∙T.W l:=by
    apply Submodule.mem_span_singleton.mpr
    refine ⟨d⁻¹,?_⟩
    rw [←hd,smul_smul,inv_mul_cancel₀ hd0,one_smul]
  have hBA':B*A.test∈K∙T.W l:=(show K∙X≤K∙T.W l from (Submodule.span_singleton_le_iff_mem _ _).mpr hX) hBA
  obtain ⟨e,he⟩:=Submodule.mem_span_singleton.mp hBA'
  let u:Fin 21→K:=fun v=>T.alpha A.test v*T.beta B v
  have hsum:∑v∈J,u v•T.W v=B*A.test:=by
    have hh:=R.exact.mul_eq A.test B
    rw [←hh]
    exact Finset.sum_subset (Finset.subset_univ _) (fun v _ hv=>by
      have hz:T.beta B v=0:=by
        have hn:v∉activeSlice T.rotate.rotate B:=by rw [R.Beq];exact hv
        change T.rotate.rotate.gamma B v=0
        simpa [activeSlice] using hn
      simp [u,hz])
  have hul:u l=0:=by
    change R.T.alpha A.test l*T.beta B l=0
    rw [oldempty_AB_kill666 R D i hi A l hlAB,zero_mul]
  have hLI:LinearIndependent K (fun v:{v // v∈J}=>T.W v.val):=by
    let f:{v // v∈J}→{v // v∈oddBunion}:=fun v=>⟨v.val,by
      have hv:v.val∈oddSetsB k:=v.property
      fin_cases j
      · exact Finset.mem_union_right _ hv
      · exact Finset.mem_union_left _ hv⟩
    exact (oldB_W_independent666 R D).comp f (fun a b he=>Subtype.ext (congrArg (fun x:{v // v∈oddBunion}=>x.val) he))
  let t:{v // v∈J}→K:=fun v=>u v.val-if v.val=l then e else 0
  have hrel:∑v:{v // v∈J},t v•T.W v.val=0:=by
    have hsum':∑v:{v // v∈J},u v.val•T.W v.val=B*A.test:=
      (Finset.sum_subtype J (fun _=>Iff.rfl) (fun v=>u v•T.W v)).symm.trans hsum
    have hsum2:∑v:{v // v∈J},(if v.val=l then e else 0)•T.W v.val=e•T.W l:=by
      rw [Finset.sum_eq_single (⟨l,hl⟩:{v // v∈J}) (by
        intro v _ hv
        have hh:v.val≠l:=fun he=>hv (Subtype.ext he)
        simp [hh]) (by simp)]
      simp
    simp_rw [t,sub_smul,Finset.sum_sub_distrib,hsum',hsum2,he,sub_self]
  have hz:=Fintype.linearIndependent_iff.mp hLI t hrel ⟨s,hs⟩
  have hu:u s=0:=by simpa [t,hls.symm] using hz
  have hβ:T.beta B s≠0:=by
    have hh:s∈activeSlice T.rotate.rotate B:=by rw [R.Beq];exact hs
    change T.rotate.rotate.gamma B s≠0
    simpa [activeSlice] using hh
  exact (mul_eq_zero.mp hu).resolve_right hβ

#print axioms coloop_C_axis_kill666
#print axioms coloop_Bsolo_axis_kill666
end M3Odd222


/-! Exact source body: OddOldEmptyColoopTerminal.lean -/

/-! No old-empty coordinate can be a literal U coloop. A generic
selector row yields a new actual A atom by independent W factors;
a pure old-axis row gives at most four active labels and the same
contradiction. Thus a nonempty old-empty class forces product rank
at most three. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem coloop_generic_label_cover666 (j:Fin 21):
    j∈oddUnknown666∨j∈oddBunion∨j∈oddAC666∨j=oddCsolo666 0∨j=oddCsolo666 1∨j=oddAsolo666 0∨j=oddAsolo666 1:=by
  fin_cases j <;> decide

theorem coloop_pure_label_cover666 (h:Fin 2) (j:Fin 21):
    j∈oddUnknown666∨j∈oddAB666∨j∈oddSetsC h∨j=oddCsolo666 (flipOld666 h)∨
    j=oddBsolo666 (flipOld666 h)∨j=oddAsolo666 0∨j=oddAsolo666 1∨
    j∈({oddAC_C666 (flipOld666 h),oddBC_C666 (flipOld666 h),oddBsolo666 h}:Finset (Fin 21)):=by
  fin_cases h <;> fin_cases j <;> decide

set_option maxHeartbeats 1300000 in
theorem old_empty_no_U_coloop666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (i:OddN) (hi:i.val∈oldEmpty666 R.T):¬unknownUColoop666 R.T i:=by
  classical
  intro hc
  obtain ⟨A⟩:=unknown_colooop_selector666 R D i hc
  let T:=R.T
  let q:V:=(T.V i).mulVec (basisE 2)
  let p:V:=wRow T (basisE 2) i
  let G:=activeSlice T.rotate A.test
  have hG:activeSlice T.rotate (Matrix.vecMulVec q p)=G:=by rw [←A.outer]
  have hiG:i.val∈G:=by
    have hh:T.alpha A.test i=1:=by simpa using A.select i
    have hne:T.alpha A.test i≠0:=by rw [hh];exact one_ne_zero
    simpa [G,activeSlice] using (show T.rotate.gamma A.test i≠0 from hne)
  have hnew(hA:CAtom T.rotate G):False:=by
    obtain ⟨j,hj⟩:=R.coverA G hA
    exact unknown_not_A666 _ i.property j (hj.symm ▸ hiG)
  have hγ:∀j∈G,T.alpha A.test j≠0:=by
    intro j hj
    change T.rotate.gamma A.test j≠0
    simpa [G,activeSlice] using hj
  by_cases hp:∃h:Fin 2,p∈K∙(basisE (oppositeAxis h):V)
  · obtain ⟨h,hp⟩:=hp
    let H:Finset (Fin 21):=insert i.val {oddAC_C666 (flipOld666 h),oddBC_C666 (flipOld666 h),oddBsolo666 h}
    have hsub:G⊆H:=by
      intro j hj
      have hn:=hγ j hj
      rcases coloop_pure_label_cover666 h j with hN|hAB|hC|hsolo|hBsolo|h6|h7|hrest
      · have he:j=i.val:=by
          by_contra he
          have hh:=A.select ⟨j,hN⟩
          apply hn
          simpa [show (⟨j,hN⟩:OddN)≠i from fun he'=>he (congrArg Subtype.val he')] using hh
        exact Finset.mem_insert.mpr (Or.inl he)
      · exact False.elim (hn (oldempty_AB_kill666 R D i hi A j hAB))
      · exact False.elim (hn (coloop_C_axis_kill666 R i A h hp j hC))
      · subst j
        exact False.elim (hn (oldempty_Csolo_kill666 R D i hi A (flipOld666 h)))
      · subst j
        exact False.elim (hn (coloop_Bsolo_axis_kill666 R D i hi A h hp))
      · subst j
        exact False.elim (hn (A.AsoloKill 0))
      · subst j
        exact False.elim (hn (A.AsoloKill 1))
      · exact Finset.mem_insert_of_mem hrest
    have hH4:H.card≤4:=by
      have hh:=Finset.card_insert_le i.val ({oddAC_C666 (flipOld666 h),oddBC_C666 (flipOld666 h),oddBsolo666 h}:Finset (Fin 21))
      have hc:({oddAC_C666 (flipOld666 h),oddBC_C666 (flipOld666 h),oddBsolo666 h}:Finset (Fin 21)).card=3:=by fin_cases h <;> decide
      change H.card≤_ at hh
      omega
    have hup: G.card≤4:=(Finset.card_le_card hsub).trans hH4
    have hlo:=rankOne_support_mass R.exact.rotate q p A.qNZ A.pNZ
    rw [hG,Fintype.card_fin] at hlo
    have hno:=noSupportFour_of_pointCapacity R.exact.rotate (by simp)
      (exact_point_capacity3 R.exact.rotate (by simp)) (exact_point_capacity3 R.exact.rotate.reverse.rotate (by simp))
    have hne:G.card≠4:=by intro he;exact hno q p A.qNZ A.pNZ (hG ▸ he)
    exact hnew ⟨by omega,q,p,A.qNZ,A.pNZ,hG⟩
  · have hsub:G⊆insert i.val oddBunion:=by
      intro j hj
      have hn:=hγ j hj
      rcases coloop_generic_label_cover666 j with hN|hB|hAC|hC0|hC1|hA0|hA1
      · have he:j=i.val:=by
          by_contra he
          have hh:=A.select ⟨j,hN⟩
          apply hn
          simpa [show (⟨j,hN⟩:OddN)≠i from fun hh'=>he (congrArg Subtype.val hh')] using hh
        exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert_of_mem hB
      · have hh:∃h:Fin 2,j∈oddSetsA h:=by fin_cases j <;> simp [oddAC666,oddSetsA] at hAC ⊢
        obtain ⟨h,hjA⟩:=hh
        exact False.elim (hp ⟨h,active_AC_row_constraint666 R D i A j hAC h hjA hn⟩)
      · subst j;exact False.elim (hn (oldempty_Csolo_kill666 R D i hi A 0))
      · subst j;exact False.elim (hn (oldempty_Csolo_kill666 R D i hi A 1))
      · subst j;exact False.elim (hn (A.AsoloKill 0))
      · subst j;exact False.elim (hn (A.AsoloKill 1))
    have hW:=oldB_exterior_subset_W_independent666 R oddBunion
      (fun j=>by fin_cases j <;> decide) (fun j hj=>(D.Wrow j).mpr hj)
      i.val A.pNZ G hsub
    exact hnew (actualA_from_independent_W666 R.exact q p A.qNZ A.pNZ G hG hW)

theorem old_empty_product_rank_le_three666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (he:(oldEmpty666 R.T).Nonempty):Module.finrank K (directedOldProduct666 R.T)≤3:=by
  classical
  let T:=R.T
  let P:=directedOldProduct666 T
  let f:=unknownUMap666 T
  let g:=f.domRestrict P
  have hbound:=directed_old_product_dim666 R D
  change 2≤Module.finrank K P∧Module.finrank K P≤4 at hbound
  by_contra! hbig
  have hP:Module.finrank K P=4:=by
    change 3<Module.finrank K P at hbig
    omega
  have hr:g.range=P.map f:=by
    ext v
    constructor
    · rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩;exact ⟨⟨x,hx⟩,rfl⟩
  have hd:=LinearMap.finrank_range_add_finrank_ker g
  rw [hr,directed_old_product_image_rank666 R D,hP] at hd
  let H:=g.ker.map P.subtype
  have hHf:H≤f.ker:=by rintro x ⟨v,hv,rfl⟩;exact hv
  have hHP:H≤P:=by rintro x ⟨v,hv,rfl⟩;exact v.property
  have hHdim:Module.finrank K H=2:=by
    rw [←(Submodule.equivMapOfInjective P.subtype Subtype.val_injective g.ker).finrank_eq]
    omega
  have hfH:H=f.ker:=Submodule.eq_of_le_of_finrank_le hHf (by rw [hHdim,unknown_U_relrank666 R D])
  obtain ⟨i,hi⟩:=he
  let j:OddN:=⟨i,(Finset.mem_filter.mp hi).1⟩
  have hβ(k:Fin 2):unknownBeta666 T k j=0:=by
    have hh:oddBetaRow666 T i 0=0∧oddBetaRow666 T i 1=0:=(Finset.mem_filter.mp hi).2
    fin_cases k
    · exact hh.1
    · exact hh.2
  have hPv(v:OddN→K) (hv:v∈P):v j=0:=by
    obtain ⟨u,hu,w,hw,rfl⟩:=Submodule.mem_sup.mp hv
    obtain ⟨u',hu',rfl⟩:=Submodule.mem_map.mp hu
    obtain ⟨w',hw',rfl⟩:=Submodule.mem_map.mp hw
    change unknownBeta666 T 0 j*u' j+unknownBeta666 T 1 j*w' j=0
    rw [hβ 0,hβ 1,zero_mul,zero_mul,add_zero]
  have hcol:unknownUColoop666 T j:=fun v hv=>hPv v (hHP (hfH.symm ▸ hv))
  exact old_empty_no_U_coloop666 R D j hi hcol

#print axioms old_empty_no_U_coloop666
#print axioms old_empty_product_rank_le_three666
end M3Odd222


/-! Exact source body: OddRowCodeRank.lean -/

/-! The exact coordinate evaluation code and literal row span have
equal dimension. This is a linear duality statement over any field,
not a generic evaluation argument. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K X:Type*} [Field K] [Fintype X]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def rowCodeLin666 (r:X→V):V→ₗ[K](X→K):=LinearMap.pi (fun i=>dotLin (r i))

theorem rowCode_ker666 (r:X→V):(rowCodeLin666 r).ker=laneAnnihilator (Submodule.span K (Set.range r)):=by
  ext a
  constructor
  · intro ha
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    have h:Submodule.span K (Set.range r)≤(dotLin a).ker:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      have hh:=congrFun (LinearMap.mem_ker.mp ha) i
      change dotProduct (r i) a=0 at hh
      change dotProduct a (r i)=0
      rw [dotProduct_comm]
      exact hh
    exact LinearMap.mem_ker.mp (h hv)
  · intro ha
    apply LinearMap.mem_ker.mpr
    funext i
    change dotProduct (r i) a=0
    rw [dotProduct_comm]
    exact (Submodule.mem_dualAnnihilator _).mp ha _ (Submodule.subset_span ⟨i,rfl⟩)

theorem rowCode_rank666 (r:X→V):
    Module.finrank K (rowCodeLin666 r).range=Module.finrank K (Submodule.span K (Set.range r)):=by
  have he:=LinearMap.finrank_range_add_finrank_ker (rowCodeLin666 r)
  rw [rowCode_ker666,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  have hd:=laneAnnihilator_finrank (Submodule.span K (Set.range r))
  rw [Fintype.card_fin] at hd
  omega

theorem weightedRowCode_range666 (r:X→V) (b:X→K):
    (rowCodeLin666 r).range.map (M3CriticalFive.diagMul b)=(rowCodeLin666 (fun i=>b i•r i)).range:=by
  ext v
  constructor
  · rintro ⟨w,⟨a,rfl⟩,rfl⟩
    refine ⟨a,?_⟩
    funext i
    change dotProduct (b i•r i) a=b i*dotProduct (r i) a
    rw [smul_dotProduct,smul_eq_mul]
  · rintro ⟨a,rfl⟩
    refine ⟨rowCodeLin666 r a,⟨a,rfl⟩,?_⟩
    funext i
    change b i*dotProduct (r i) a=dotProduct (b i•r i) a
    rw [smul_dotProduct,smul_eq_mul]

#print axioms rowCode_ker666
#print axioms rowCode_rank666
#print axioms weightedRowCode_range666
end M3Odd222


/-! Exact source body: OddOldEmptyProductRank.lean -/

/-! Two old words have support at least five on the nine unknowns.
If their product space had rank two, both weighted subcodes would
be one-dimensional and overlap in a nonzero row. All nonempty
Gamma rows would then lie on one line. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem directed_product_rank_two_each_one666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (h2:Module.finrank K (directedOldProduct666 R.T)=2) (j:Fin 2):
    Module.finrank K (directedProduct666 R.T j)=1:=by
  classical
  let T:=R.T
  let P:=directedOldProduct666 T
  let A:=directedProduct666 T j
  change Module.finrank K P=2 at h2
  have hsub:A≤P:=by
    fin_cases j
    · exact le_sup_left
    · exact le_sup_right
  have hle:=Submodule.finrank_mono hsub
  have hmap:Module.finrank K (A.map (unknownUMap666 T))=1:=by
    rw [directed_product_image666 R D j,finrank_span_singleton]
    exact minimal_U_nonzero (exact_minimal21 R.exact (by simp)) _
  have hlo:=Submodule.finrank_map_le (unknownUMap666 T) A
  rw [hmap] at hlo
  change Module.finrank K A=1
  by_contra hn
  have he:A=P:=Submodule.eq_of_le_of_finrank_le hsub (by omega)
  rw [he,directed_old_product_image_rank666 R D] at hmap
  omega

def weightedGammaSpan666 (T:Tape) (j:Fin 2):Submodule K V:=
  Submodule.span K (Set.range fun i:OddN=>unknownBeta666 T j i•wRow T (basisE 2) i.val)

theorem weightedGamma_rank666 (T:Tape) (j:Fin 2):
    Module.finrank K (weightedGammaSpan666 T j)=Module.finrank K (directedProduct666 T j):=by
  rw [weightedGammaSpan666,←rowCode_rank666]
  change Module.finrank K (rowCodeLin666 (fun i:OddN=>unknownBeta666 T j i•wRow T (basisE 2) i.val)).range=_
  rw [←weightedRowCode_range666]
  rfl

theorem old_beta_words_overlap666 (R:NormalOdd666 K) (D:OddSixAxes666 R):
    ∃i:OddN,unknownBeta666 R.T 0 i≠0∧unknownBeta666 R.T 1 i≠0:=by
  classical
  let L:=oddBetaWord666 R.T 0
  let H:=oddBetaWord666 R.T 1
  have hL:=old_beta_word_support_five666 R D 0
  have hH:=old_beta_word_support_five666 R D 1
  change 5≤L.card at hL
  change 5≤H.card at hH
  have hsub:L∪H⊆oddUnknown666:=Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hc:=Finset.card_le_card hsub
  rw [oddUnknown_card666] at hc
  have he:=Finset.card_union_add_card_inter L H
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega : 0<(L∩H).card)
  have hiL: i∈L:=(Finset.mem_inter.mp hi).1
  have hiH: i∈H:=(Finset.mem_inter.mp hi).2
  exact ⟨⟨i,(Finset.mem_filter.mp hiL).1⟩,(Finset.mem_filter.mp hiL).2,(Finset.mem_filter.mp hiH).2⟩

theorem directed_rank_two_forces_gamma_one666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (h2:Module.finrank K (directedOldProduct666 R.T)=2):
    Module.finrank K (oldGammaSpan666 R.T)≤1:=by
  classical
  let T:=R.T
  obtain ⟨i,hi0,hi1⟩:=old_beta_words_overlap666 R D
  let w:V:=wRow T (basisE 2) i.val
  have hw0:w≠0:=fun he=>Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oddBunion) i.property ((D.Wrow i).mp he)
  have hw(j:Fin 2):w∈weightedGammaSpan666 T j:=by
    have hh:unknownBeta666 T j i•w∈weightedGammaSpan666 T j:=Submodule.subset_span ⟨i,rfl⟩
    have hn:unknownBeta666 T j i≠0:=by
      fin_cases j
      · exact hi0
      · exact hi1
    exact (Submodule.smul_mem_iff _ hn).mp hh
  have hline(j:Fin 2):weightedGammaSpan666 T j=K∙w:=by
    apply (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hw j)) _).symm
    rw [finrank_span_singleton hw0,weightedGamma_rank666,directed_product_rank_two_each_one666 R D h2 j]
  have hsub:oldGammaSpan666 T≤K∙w:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    let j:OddN:=⟨u.val,(Finset.mem_sdiff.mp u.property).1⟩
    have hn:∃h:Fin 2,unknownBeta666 T h j≠0:=by
      by_contra! h
      have hE:u.val∈oldEmpty666 T:=Finset.mem_filter.mpr ⟨j.property,by exact ⟨h 0,h 1⟩⟩
      exact (Finset.mem_sdiff.mp u.property).2 hE
    obtain ⟨h,hh⟩:=hn
    rw [←hline h]
    exact (Submodule.smul_mem_iff _ hh).mp (Submodule.subset_span ⟨j,rfl⟩)
  have hcap:=Submodule.finrank_mono hsub
  rw [finrank_span_singleton hw0] at hcap
  exact hcap

theorem old_empty_product_rank_three666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (he:(oldEmpty666 R.T).Nonempty) (hd:2≤Module.finrank K (oldGammaSpan666 R.T)):
    Module.finrank K (directedOldProduct666 R.T)=3:=by
  have hu:=old_empty_product_rank_le_three666 R D he
  have hlo:2≤Module.finrank K (directedOldProduct666 R.T):=(directed_old_product_dim666 R D).1
  by_contra hne
  have h2:Module.finrank K (directedOldProduct666 R.T)=2:=by omega
  have hh:=directed_rank_two_forces_gamma_one666 R D h2
  omega

#print axioms directed_rank_two_forces_gamma_one666
#print axioms old_empty_product_rank_three666
end M3Odd222

