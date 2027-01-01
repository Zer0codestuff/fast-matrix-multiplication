import BCodeCorePack


/- SOURCE R09ProductPrelim.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
/-- The native slice rank guard: a nonzero R word supported on L needs
at least two independent held B columns. -/
def RSupportGuard (B R:Submodule K (I→K)):Prop:=
  ∀r∈R,r≠0→∀L:Finset I,wordSupp r⊆L→2≤Module.finrank K (codeRestrict B L)

structure ProductConfig (A B C S R:Submodule K (I→K)):Prop where
  slots:Fintype.card I=9
  Bdim:Module.finrank K B=6
  Sle:S≤A
  Rle:R≤C
  Sdim:Module.finrank K S=3
  Rdim:Module.finrank K R=2
  noOneS:NoOne S
  noOneB:NoOne B
  noOneR:NoOne R
  noTwoS:NoTwoThree S
  noTwoB:NoTwoThree B
  Rlarge:6≤(bankSupp R).card
  product:S*R≤laneAnnihilator B
  Sfull:Module.finrank K (codeRestrict B (bankSupp S))=6
  guard:RSupportGuard B R

theorem ProductConfig.annDim {A B C S R:Submodule K (I→K)} (h:ProductConfig A B C S R):
    Module.finrank K (laneAnnihilator B)=3:=by
  have hh:=laneAnnihilator_finrank B
  rw [h.Bdim,h.slots] at hh
  omega

theorem ProductConfig.Srestrict {A B C S R:Submodule K (I→K)} (h:ProductConfig A B C S R):
    2≤Module.finrank K (codeRestrict S (bankSupp R)):=by
  classical
  have hcard:(bankSupp R)ᶜ.card≤3:=by
    rw [Finset.card_compl,h.slots]
    have hh:=h.Rlarge
    omega
  have hdim:=codeSection_dim_compl S (bankSupp R)
  have hh:=h.noTwoS _ hcard
  rw [h.Sdim] at hdim
  omega

theorem ProductConfig.Hdim_bounds {A B C S R:Submodule K (I→K)} (h:ProductConfig A B C S R):
    2≤Module.finrank K (S*R)∧Module.finrank K (S*R)≤3:=
  ⟨h.Srestrict.trans (product_rank_lower_restriction S R),(Submodule.finrank_mono h.product).trans h.annDim.le⟩

theorem ProductConfig.Slarge {A B C S R:Submodule K (I→K)} (h:ProductConfig A B C S R):8≤(bankSupp S).card:=by
  have he: S*R≤codeSection (laneAnnihilator B) (bankSupp S):=by
    intro x hx
    refine (mem_codeSection _ _ _).mpr ⟨h.product hx,?_⟩
    intro i hi
    have hz:i∉bankSupp (S*R):=by rw [bankSupp_product];simp [hi]
    exact notMem_bankSupp (S*R) i hz x hx
  have hd:=Submodule.finrank_mono he
  have hh:=codeAnn_section_dim B (bankSupp S)
  rw [h.Sfull] at hh
  have hg:=h.Hdim_bounds.1
  omega

theorem ProductConfig.Rrestrict {A B C S R:Submodule K (I→K)} (h:ProductConfig A B C S R):
    Module.finrank K (codeRestrict R (bankSupp S))=2:=by
  classical
  have hcard:(bankSupp S)ᶜ.card≤1:=by rw [Finset.card_compl,h.slots];have hh:=h.Slarge;omega
  have hzero:=codeSection_zero_of_noOne R h.noOneR _ hcard
  have hd:=codeSection_dim_compl R (bankSupp S)
  rw [hzero,finrank_bot] at hd
  rw [h.Rdim] at hd
  omega

theorem ProductConfig.H3_eq {A B C S R:Submodule K (I→K)} (h:ProductConfig A B C S R)
    (h3:Module.finrank K (S*R)=3):S*R=laneAnnihilator B:=
  Submodule.eq_of_le_of_finrank_le h.product (by rw [h3,h.annDim])

theorem ProductConfig.H3_full {A B C S R:Submodule K (I→K)} (h:ProductConfig A B C S R)
    (h3:Module.finrank K (S*R)=3):bankSupp S=Finset.univ∧bankSupp R=Finset.univ:=by
  have he:=codeAnn_full_of_noOne B h.noOneB
  rw [←h.H3_eq h3,bankSupp_product] at he
  constructor <;>apply Finset.eq_univ_of_forall <;>intro i <;>
    have hh: i∈bankSupp S∩bankSupp R:=he.symm ▸ Finset.mem_univ i
  · exact (Finset.mem_inter.mp hh).1
  · exact (Finset.mem_inter.mp hh).2

theorem ProductConfig.image_dimension {A B C S R:Submodule K (I→K)} (h:ProductConfig A B C S R):
    Module.finrank K (codeRestrict S (bankSupp R))=Module.finrank K (S*R):=by
  have hh:=h.Hdim_bounds
  by_cases h3:Module.finrank K (S*R)=3
  · have hJ:bankSupp R=Finset.univ:=(h.H3_full h3).2
    have hsec:=codeSection_dim_compl S (bankSupp R)
    have hcard:(bankSupp R)ᶜ.card≤1:=by simp [hJ]
    have hz:=codeSection_zero_of_noOne S h.noOneS _ hcard
    rw [hz,finrank_bot] at hsec
    rw [h.Sdim] at hsec
    omega
  · have hs:=h.Srestrict
    have hl:=product_rank_lower_restriction S R
    omega
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.ProductConfig.image_dimension

/- SOURCE R09ActiveRatio.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
noncomputable def activeValues (H:Submodule K (I→K)) (c:I→K):Finset K:=by
  classical
  exact (bankSupp H).image c
noncomputable def activeFiber (H:Submodule K (I→K)) (c:I→K) (lam:K):Finset I:=bankSupp H∩ratioFiber c lam

theorem activeFiber_section (H:Submodule K (I→K)) (c:I→K) (lam:K):
    codeSection H (activeFiber H c lam)=codeSection H (ratioFiber c lam):=by
  classical
  apply le_antisymm (codeSection_mono_sets H Finset.inter_subset_right)
  intro x hx
  obtain ⟨hx,hz⟩:=(mem_codeSection H _ x).mp hx
  refine (mem_codeSection H _ x).mpr ⟨hx,?_⟩
  intro i hi
  by_cases hh:i∈bankSupp H
  · exact hz i (fun hi'=>hi (Finset.mem_inter.mpr ⟨hh,hi'⟩))
  · exact notMem_bankSupp H i hh x hx

theorem activeFiber_nonempty (H:Submodule K (I→K)) (c:I→K) (lam:K) (hlam:lam∈activeValues H c):
    (activeFiber H c lam).Nonempty:=by
  classical
  obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hlam
  exact ⟨i,Finset.mem_inter.mpr ⟨hi,(ratioFiber_mem c lam i).mpr he⟩⟩

theorem activeFiber_section_support (H:Submodule K (I→K)) (c:I→K) (hc:∀x∈H,c*x∈H) (lam:K):
    bankSupp (codeSection H (activeFiber H c lam))=activeFiber H c lam:=by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨x,hx,hxi⟩:=(mem_bankSupp _ i).mp hi
    by_contra hn
    exact hxi (((mem_codeSection _ _ _).mp hx).2 i hn)
  · intro hi
    obtain ⟨hH,hlam⟩:=Finset.mem_inter.mp hi
    obtain ⟨x,hx,hxi⟩:=(mem_bankSupp H i).mp hH
    let y:=M3Atoms.coordinateProjection (ratioFiber c lam) x
    have hy:y∈codeSection H (activeFiber H c lam):=by
      rw [activeFiber_section]
      exact (mem_codeSection _ _ _).mpr ⟨ratioFiber_stable H c hc lam x hx,by intro j hj;simp [y,M3Atoms.coordinateProjection_apply,hj]⟩
    exact (mem_bankSupp _ i).mpr ⟨y,hy,by simpa [y,M3Atoms.coordinateProjection_apply,hlam] using hxi⟩

theorem activeFiber_dim_pos (H:Submodule K (I→K)) (c:I→K) (hc:∀x∈H,c*x∈H) (lam:K)
    (hlam:lam∈activeValues H c):1≤Module.finrank K (codeSection H (activeFiber H c lam)):=by
  classical
  obtain ⟨i,hi⟩:=activeFiber_nonempty H c lam hlam
  rw [←activeFiber_section_support H c hc lam] at hi
  obtain ⟨x,hx,hxi⟩:=(mem_bankSupp _ i).mp hi
  have hx0:x≠0:=by intro he;exact hxi (by simp [he])
  exact (finrank_span_singleton hx0).ge.trans (Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx))

theorem activeFiber_sum_dim (H:Submodule K (I→K)) (c:I→K) (hc:∀x∈H,c*x∈H):
    ∑ lam∈activeValues H c,Module.finrank K (codeSection H (activeFiber H c lam))=Module.finrank K H:=by
  classical
  have hsub:activeValues H c⊆Finset.univ.image c:=Finset.image_subset_image (Finset.subset_univ _)
  have he: (∑ lam∈activeValues H c,Module.finrank K (codeSection H (ratioFiber c lam)))=
      ∑ lam∈Finset.univ.image c,Module.finrank K (codeSection H (ratioFiber c lam)):=by
    apply Finset.sum_subset hsub
    intro lam hlam hn
    have hzero:activeFiber H c lam=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hH,hc'⟩:=Finset.mem_inter.mp hi
      exact hn (Finset.mem_image.mpr ⟨i,hH,(ratioFiber_mem c lam i).mp hc'⟩)
    rw [←activeFiber_section,hzero]
    have hsec:codeSection H ∅=⊥:=by
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      funext i;exact ((mem_codeSection H _ _).mp hx).2 i (by simp)
    simp [hsec]
  calc
    _=∑ lam∈activeValues H c,Module.finrank K (codeSection H (ratioFiber c lam)):=by
      apply Finset.sum_congr rfl
      intro lam hlam
      rw [activeFiber_section]
    _=_:=he.trans (ratioFiber_sum_dimension H c hc)

theorem activeFiber_sum_card (H:Submodule K (I→K)) (c:I→K):
    ∑ lam∈activeValues H c,(activeFiber H c lam).card=(bankSupp H).card:=by
  classical
  have he (lam:K):activeFiber H c lam=(bankSupp H).filter (fun i=>c i=lam):=by
    ext i;simp [activeFiber,ratioFiber_mem]
  simp only [he]
  exact (Finset.card_eq_sum_card_fiberwise (s:=bankSupp H) (t:=activeValues H c) (f:=c)
      (fun i hi=>Finset.mem_image.mpr ⟨i,hi,rfl⟩)).symm

theorem activeValues_card_le (H:Submodule K (I→K)) (c:I→K) (hc:∀x∈H,c*x∈H):
    (activeValues H c).card≤Module.finrank K H:=by
  classical
  rw [←activeFiber_sum_dim H c hc]
  calc
    (activeValues H c).card=∑lam∈activeValues H c,1:=by simp
    _≤_:=Finset.sum_le_sum (fun lam hlam=>activeFiber_dim_pos H c hc lam hlam)

theorem activeFiber_projection_stable (H:Submodule K (I→K)) (c:I→K) (hc:∀x∈H,c*x∈H) (lam:K)
    (x:I→K) (hx:x∈H):M3Atoms.coordinateProjection (activeFiber H c lam) x∈H:=by
  classical
  have he:M3Atoms.coordinateProjection (activeFiber H c lam) x=M3Atoms.coordinateProjection (ratioFiber c lam) x:=by
    funext i
    rw [M3Atoms.coordinateProjection_apply,M3Atoms.coordinateProjection_apply]
    by_cases hH:i∈bankSupp H
    · simp [activeFiber,hH]
    · have h0:=notMem_bankSupp H i hH x hx
      simp [h0]
  rw [he]
  exact ratioFiber_stable H c hc lam x hx

theorem activeFiber_restrictDim (H:Submodule K (I→K)) (c:I→K) (hc:∀x∈H,c*x∈H) (lam:K):
    Module.finrank K (codeRestrict H (activeFiber H c lam))=Module.finrank K (codeSection H (activeFiber H c lam)):=by
  classical
  let G:=activeFiber H c lam
  have he:H.map (M3Atoms.coordinateProjection G)=codeSection H G:=by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (mem_codeSection _ _ _).mpr ⟨activeFiber_projection_stable H c hc lam x hx,by intro i hi;simp [M3Atoms.coordinateProjection_apply,hi]⟩
    · intro x hx
      obtain ⟨hx,hz⟩:=(mem_codeSection _ _ _).mp hx
      refine ⟨x,hx,?_⟩
      funext i
      by_cases hi:i∈G <;>simp [M3Atoms.coordinateProjection_apply,hi,hz]
  rw [←he,coordinateProjection_rank]
  rfl

theorem oneDim_word_support (H:Submodule K (I→K)) (hH:Module.finrank K H=1) (x:I→K) (hx:x∈H) (hx0:x≠0):
    wordSupp x=bankSupp H:=by
  classical
  have he:K∙x=H:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    (by rw [hH,finrank_span_singleton hx0])
  apply Finset.Subset.antisymm (wordSupp_subset_bankSupp H x hx)
  intro i hi
  obtain ⟨y,hy,hyi⟩:=(mem_bankSupp H i).mp hi
  rw [←he] at hy
  obtain ⟨lam,rfl⟩:=Submodule.mem_span_singleton.mp hy
  apply (mem_wordSupp x i).mpr
  intro h0
  exact hyi (by simp [Pi.smul_apply,h0])

end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.activeFiber_sum_dim
#print axioms M3Graph.R09Loc.activeFiber_section_support
#print axioms M3Graph.R09Loc.activeFiber_restrictDim
#print axioms M3Graph.R09Loc.oneDim_word_support

/- SOURCE R09ProductRatio.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

structure ProductRatio (S R:Submodule K (I→K)) where
  r:I→K
  r':I→K
  hr:r∈R
  hr':r'∈R
  support:wordSupp r=bankSupp R
  image:S.map (diagMul r)=S*R
  values:2≤(activeValues (S*R) (fun i=>r' i/r i)).card

def ProductRatio.ratio {S R:Submodule K (I→K)} (g:ProductRatio S R):I→K:=fun i=>g.r' i/g.r i

theorem ProductRatio.stable_other {S R:Submodule K (I→K)} (g:ProductRatio S R) (r'':I→K) (hr'':r''∈R):
    ∀x∈S*R,(fun i=>r'' i/g.r i)*x∈S*R:=by
  intro x hx
  rw [←g.image] at hx
  obtain ⟨s,hs,rfl⟩:=hx
  have he:(fun i=>r'' i/g.r i)*diagMul g.r s=r''*s:=by
    funext i
    by_cases hi:g.r i=0
    · have hJ:i∉bankSupp R:=by rw [←g.support,mem_wordSupp];simp [hi]
      have h' := notMem_bankSupp R i hJ r'' hr''
      simp [diagMul,Pi.mul_apply,hi,h']
    · simp [diagMul,Pi.mul_apply]
      field_simp [hi]
  rw [he]
  simpa only [mul_comm] using (Submodule.mul_mem_mul hs hr'' : s*r'' ∈ S*R)

theorem ProductRatio.stable {S R:Submodule K (I→K)} (g:ProductRatio S R):
    ∀x∈S*R,g.ratio*x∈S*R:=g.stable_other g.r' g.hr'

/-- The diagonal multiplier is not constant on the active product support:
otherwise all R words restrict to one line on the S support. -/
theorem ProductConfig.make_ratio {A B C S R:Submodule K (I→K)} (h:ProductConfig A B C S R):
    Nonempty (ProductRatio S R):=by
  classical
  obtain ⟨r,hr,hJ⟩:=full_generic_word R
  have hdim:=diagMul_support_rank S r _ hJ
  have hle:S.map (diagMul r)≤S*R:=by
    rintro _ ⟨s,hs,rfl⟩
    change r*s∈S*R
    simpa only [mul_comm] using (Submodule.mul_mem_mul hs hr : s*r ∈ S*R)
  have he:S.map (diagMul r)=S*R:=Submodule.eq_of_le_of_finrank_le hle (by rw [hdim,h.image_dimension])
  have hact:(bankSupp (S*R)).Nonempty:=by
    by_contra hn
    have he:bankSupp (S*R)=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    have hh:S*R=⊥:=by
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      funext i
      exact notMem_bankSupp _ i (by simp [he]) _ hx
    have hd:=h.Hdim_bounds.1
    rw [hh,finrank_bot] at hd
    omega
  obtain ⟨i0,hi0⟩:=hact
  have htwo:∃r'∈R,2≤(activeValues (S*R) (fun i=>r' i/r i)).card:=by
    by_contra hn
    push_neg at hn
    let L:Submodule K ((bankSupp S)→K):=K∙(supportRestrict (bankSupp S) r)
    have hle:codeRestrict R (bankSupp S)≤L:=by
      rintro _ ⟨r',hr',rfl⟩
      let c:I→K:=fun i=>r' i/r i
      have hcard:(activeValues (S*R) c).card≤1:=by
        have hh:=hn r' hr'
        change (activeValues (S*R) c).card<2 at hh
        omega
      have he:supportRestrict (bankSupp S) r'=c i0•supportRestrict (bankSupp S) r:=by
        funext i
        change r' i.val=c i0*r i.val
        by_cases hi:i.val∈bankSupp R
        · have hi':i.val∈bankSupp (S*R):=by rw [bankSupp_product];exact Finset.mem_inter.mpr ⟨i.property,hi⟩
          have hci:c i.val=c i0:=Finset.card_le_one.mp hcard _ (Finset.mem_image.mpr ⟨i.val,hi',rfl⟩) _ (Finset.mem_image.mpr ⟨i0,hi0,rfl⟩)
          rw [←hci]
          have hr0:r i.val≠0:=(mem_wordSupp r i.val).mp (hJ.symm ▸ hi)
          simp [c,hr0]
        · rw [notMem_bankSupp R i.val hi r' hr',notMem_bankSupp R i.val hi r hr,mul_zero]
      rw [he]
      exact L.smul_mem _ (Submodule.mem_span_singleton_self _)
    have hh:=Submodule.finrank_mono hle
    rw [h.Rrestrict] at hh
    have hL:Module.finrank K L≤1:=by
      by_cases h0:supportRestrict (bankSupp S) r=0
      · change Module.finrank K (K∙(supportRestrict (bankSupp S) r))≤1
        rw [h0,Submodule.span_zero_singleton,finrank_bot]
        omega
      · rw [show L=K∙(supportRestrict (bankSupp S) r) from rfl,finrank_span_singleton h0]
    omega
  obtain ⟨r',hr',htwo⟩:=htwo
  exact ⟨⟨r,r',hr,hr',hJ,he,htwo⟩⟩

theorem ProductRatio.section_guard_two [DecidableEq K] {S R:Submodule K (I→K)} (g:ProductRatio S R)
    (hJ:bankSupp (S*R)=bankSupp R) (lam μ:K) (hne:lam≠μ)
    (hval:activeValues (S*R) g.ratio={lam,μ}):
    ∃w∈R,w≠0∧wordSupp w=activeFiber (S*R) g.ratio lam:=by
  classical
  let w:=g.r'-μ•g.r
  have hw:w∈R:=R.sub_mem g.hr' (R.smul_mem _ g.hr)
  have he:wordSupp w=activeFiber (S*R) g.ratio lam:=by
    ext i
    rw [mem_wordSupp,activeFiber,Finset.mem_inter,ratioFiber_mem,hJ]
    by_cases hi:i∈bankSupp R
    · have hr0:g.r i≠0:=(mem_wordSupp g.r i).mp (g.support.symm ▸ hi)
      have hval':g.ratio i∈({lam,μ}:Finset K):=by
        rw [←hval]
        unfold activeValues
        letI : DecidableEq K := Classical.decEq K
        exact Finset.mem_image.mpr ⟨i,hJ.symm ▸ hi,rfl⟩
      have hcases:g.ratio i=lam∨g.ratio i=μ:=by simpa using hval'
      have hformula:w i=(g.ratio i-μ)*g.r i:=by
        simp [ProductRatio.ratio,w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        field_simp [hr0]
        <;>ring
      rw [hformula]
      simp only [hi,true_and,mul_ne_zero_iff,hr0,and_true,sub_ne_zero]
      rcases hcases with h0|h0 <;>simp [h0,hne,hne.symm,hr0]
    · have hr0:=notMem_bankSupp R i hi g.r g.hr
      have hr'0:=notMem_bankSupp R i hi g.r' g.hr'
      simp [hi,w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hr0,hr'0]
  have hlam:lam∈activeValues (S*R) g.ratio:=by simp [hval]
  obtain ⟨i,hi⟩:=activeFiber_nonempty (S*R) g.ratio lam hlam
  have hnon:w≠0:=by intro hz;rw [←he,mem_wordSupp,hz] at hi;simp at hi
  exact ⟨w,hw,hnon,he⟩
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.ProductConfig.make_ratio
#print axioms M3Graph.R09Loc.ProductRatio.section_guard_two

/- SOURCE R09ProductCase3.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
/-- The three-dimensional product case forces too few labels, or a
nonzero R slice with a one-dimensional held column span. -/
theorem ProductConfig.Hdim_two {A B C S R:Submodule K (I→K)} (h:ProductConfig A B C S R):
    Module.finrank K (S*R)=2:=by
  classical
  have hdim:=h.Hdim_bounds
  by_contra hn
  have h3:Module.finrank K (S*R)=3:=by omega
  let H:=S*R
  have hH:H=laneAnnihilator B:=h.H3_eq h3
  have hfull:bankSupp H=Finset.univ:=hH.symm ▸ codeAnn_full_of_noOne B h.noOneB
  have hRfull:bankSupp R=Finset.univ:=(h.H3_full h3).2
  obtain ⟨g⟩:=h.make_ratio
  let c:=g.ratio
  let E:=activeValues H c
  let G:=activeFiber H c
  let d:K→Nat:=fun lam=>Module.finrank K (codeSection H (G lam))
  have hElo:2≤E.card:=g.values
  have hEhi:E.card≤3:=by
    have hh:=activeValues_card_le H c g.stable
    change E.card≤Module.finrank K (S*R) at hh
    omega
  have hsum:∑lam∈E,d lam=3:=by simpa only [H,E,G,d,h3] using activeFiber_sum_dim H c g.stable
  have hpos (lam:K) (hlam:lam∈E):1≤d lam:=activeFiber_dim_pos H c g.stable lam hlam
  have hcap (lam:K) (hlam:d lam=1):(G lam).card≤2:=by
    apply dual_restriction_rank_one_cap B h.noTwoB
    rw [←hH,activeFiber_restrictDim H c g.stable]
    exact hlam.le
  by_cases hE2:E.card=2
  · obtain ⟨lam,μ,hne,hpair⟩:=Finset.card_eq_two.mp hE2
    have hs:d lam+d μ=3:=by simpa [hpair,hne] using hsum
    have hlam:lam∈E:=by simp [hpair]
    have hμ:μ∈E:=by simp [hpair]
    have hplam:=hpos lam hlam;have hpμ:=hpos μ hμ
    have hJ:bankSupp H=bankSupp R:=hfull.trans hRfull.symm
    have hcontr (a b:K) (hne:a≠b) (hp:E={a,b}) (ha:d a=1):False:=by
      obtain ⟨w,hw,hw0,he⟩:=g.section_guard_two hJ a b hne hp
      have hlow:=h.guard w hw hw0 (G a) he.le
      have hcard:=hcap a ha
      have hdim:=codeAnn_section_dim B (G a)
      rw [←hH] at hdim
      change d a+Module.finrank K (codeRestrict B (G a))=(G a).card at hdim
      omega
    by_cases hlam1:d lam=1
    · exact hcontr lam μ hne hpair hlam1
    · have hμ1:d μ=1:=by omega
      exact hcontr μ lam hne.symm (by simpa [Finset.pair_comm] using hpair) hμ1
  · have hE3:E.card=3:=by omega
    have hAll (lam:K) (hlam:lam∈E):d lam=1:=by
      have hother:(E.erase lam).card≤∑μ∈E.erase lam,d μ:=by
        calc
          (E.erase lam).card=∑μ∈E.erase lam,1:=by simp
          _≤_:=Finset.sum_le_sum (fun μ hμ=>hpos μ (Finset.mem_of_mem_erase hμ))
      have hcar:(E.erase lam).card=2:=by rw [Finset.card_erase_of_mem hlam,hE3]
      have he:=Finset.sum_erase_add E (fun μ=>d μ) hlam
      rw [hsum] at he
      have hp:=hpos lam hlam
      omega
    have hsumCard:=activeFiber_sum_card H c
    change (∑lam∈E,(G lam).card)=(bankSupp H).card at hsumCard
    rw [hfull,Finset.card_univ,h.slots] at hsumCard
    have hcard:(∑lam∈E,(G lam).card)≤∑lam∈E,2:=Finset.sum_le_sum (fun lam hlam=>hcap lam (hAll lam hlam))
    rw [hsumCard] at hcard
    simp [hE3] at hcard
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.ProductConfig.Hdim_two

/- SOURCE R09ProductCase2.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

/-- The common inactive pair forced by a product of an S 3-space and an
R pencil. The R pencil has no tests supported on one or two of the nine
terms, and the sole small-support S ray is precisely the inactive pair. -/
structure ProductPair (S R:Submodule K (I→K)):Prop where
  two:(bankSupp R)ᶜ.card=2
  supp:bankSupp (S*R)=bankSupp R
  Rmin:∀r∈R,r≠0→3≤(wordSupp r).card
  smallS:∀s∈S,s≠0→(wordSupp s).card≤2→wordSupp s=(bankSupp R)ᶜ
  SsmallExists:∃s∈S,s≠0∧wordSupp s=(bankSupp R)ᶜ

theorem ProductConfig.inactive_pair {A B C S R:Submodule K (I→K)} (h:ProductConfig A B C S R):
    (bankSupp R)ᶜ.card=2∧bankSupp (S*R)=bankSupp R:=by
  classical
  let H:=S*R
  let N:=laneAnnihilator B
  let K0:Finset I:=(bankSupp H)ᶜ
  let J:=bankSupp R
  have hH:Module.finrank K H=2:=h.Hdim_two
  have hle:H≤codeSection N K0ᶜ:=by
    intro x hx
    refine (mem_codeSection N _ _).mpr ⟨h.product hx,?_⟩
    intro i hi
    have hnot:i∉bankSupp H:=by simpa [K0] using hi
    exact notMem_bankSupp H i hnot x hx
  have hsec:=Submodule.finrank_mono hle
  have hdim:=codeSection_dim_compl N K0
  have hN:=h.annDim
  have hRest:Module.finrank K (codeRestrict N K0)≤1:=by
    change Module.finrank K H≤Module.finrank K (codeSection N K0ᶜ) at hsec
    change Module.finrank K H=2 at hH
    change Module.finrank K N=3 at hN
    omega
  have hK0:=dual_restriction_rank_one_cap B h.noTwoB K0 hRest
  have hSJ:Module.finrank K (codeSection S Jᶜ)=1:=by
    have hd:=codeSection_dim_compl S J
    have he:=h.image_dimension
    change Module.finrank K (codeRestrict S J)=Module.finrank K H at he
    rw [h.Sdim,he] at hd
    omega
  have hn:codeSection S Jᶜ≠⊥:=by intro he;rw [he,finrank_bot] at hSJ;omega
  obtain ⟨s,hs,hs0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨hsS,hsJ⟩:=(mem_codeSection S Jᶜ s).mp hs
  have hsup:wordSupp s⊆Jᶜ:=by
    intro i hi;by_contra hn;exact (mem_wordSupp s i).mp hi (hsJ i hn)
  have hmin:=h.noOneS s hsS hs0
  have hcard:=Finset.card_le_card hsup
  have hJsub:Jᶜ⊆K0:=by
    intro i hi
    change i∈(bankSupp H)ᶜ
    rw [bankSupp_product,Finset.mem_compl,Finset.mem_inter]
    exact fun h0=>Finset.mem_compl.mp hi h0.2
  have hcardJ:=Finset.card_le_card hJsub
  have hEq:Jᶜ=K0:=Finset.eq_of_subset_of_card_le hJsub (by omega)
  have hTwo:Jᶜ.card=2:=by omega
  refine ⟨hTwo,?_⟩
  have he:=congrArg (fun L:Finset I=>Lᶜ) hEq
  simpa [J,K0,H] using he.symm

theorem ProductConfig.product_pair {A B C S R:Submodule K (I→K)} (h:ProductConfig A B C S R):ProductPair S R:=by
  classical
  let H:=S*R
  let J:=bankSupp R
  obtain ⟨hJ2,hJ⟩:=h.inactive_pair
  have hH:Module.finrank K H=2:=h.Hdim_two
  obtain ⟨g⟩:=h.make_ratio
  let c:=g.ratio
  let E:=activeValues H c
  let G:=activeFiber H c
  let d:K→Nat:=fun lam=>Module.finrank K (codeSection H (G lam))
  have hE2:E.card=2:=by
    have hh:=g.values
    have hle:=activeValues_card_le H c g.stable
    change 2≤E.card at hh
    change E.card≤Module.finrank K H at hle
    omega
  obtain ⟨lam,μ,hne,hpair⟩:=Finset.card_eq_two.mp hE2
  have hsum:d lam+d μ=2:=by
    have hh:=activeFiber_sum_dim H c g.stable
    change (∑a∈E,d a)=Module.finrank K H at hh
    simpa [hpair,hne,hH] using hh
  have hlam:d lam≥1:=activeFiber_dim_pos H c g.stable lam (by simp [E,hpair])
  have hμ:d μ≥1:=activeFiber_dim_pos H c g.stable μ (by simp [E,hpair])
  have hone (a:K) (ha:a∈E):d a=1:=by
    rw [hpair] at ha
    rcases (Finset.mem_insert.mp ha) with h0|h0
    · rw [h0];omega
    · have h0':a=μ:=Finset.mem_singleton.mp h0
      rw [h0'];omega
  have hlarge (a:K) (ha:a∈E):3≤(G a).card:=by
    have hcontr (a b:K) (hne:a≠b) (hp:E={a,b}):3≤(G a).card:=by
      obtain ⟨w,hw,hw0,he⟩:=g.section_guard_two hJ a b hne hp
      have hlow:=h.guard w hw hw0 (G a) he.le
      have hsec:codeSection H (G a)≤codeSection (laneAnnihilator B) (G a):=by
        intro x hx
        obtain ⟨hx,hz⟩:=(mem_codeSection H _ x).mp hx
        exact (mem_codeSection _ _ _).mpr ⟨h.product hx,hz⟩
      have hd:=Submodule.finrank_mono hsec
      have hdim:=codeAnn_section_dim B (G a)
      have hpos:=hone a (by simp [hp])
      change d a≤Module.finrank K (codeSection (laneAnnihilator B) (G a)) at hd
      omega
    rw [hpair] at ha
    rcases Finset.mem_insert.mp ha with h0|h0
    · rw [h0];exact hcontr lam μ hne hpair
    · rw [Finset.mem_singleton.mp h0]
      exact hcontr μ lam hne.symm (by simpa [Finset.pair_comm] using hpair)
  have hRmin:∀r∈R,r≠0→3≤(wordSupp r).card:=by
    intro r hr hr0
    obtain ⟨i,hi⟩:=(Function.ne_iff.mp hr0)
    have hri:r i≠0:=hi
    have hiJ:i∈J:=(mem_bankSupp R i).mpr ⟨r,hr,hri⟩
    have hiH:i∈bankSupp H:=hJ.symm ▸ hiJ
    let a:=c i
    have ha:a∈E:=Finset.mem_image.mpr ⟨i,hiH,rfl⟩
    have hiG:i∈G a:=Finset.mem_inter.mpr ⟨hiH,(ratioFiber_mem c a i).mpr rfl⟩
    obtain ⟨x,hx,hxs⟩:=full_generic_word (codeSection H (G a))
    rw [activeFiber_section_support H c g.stable] at hxs
    have hx0:x i≠0:=(mem_wordSupp x i).mp (hxs.symm ▸ hiG)
    have hg0:g.r i≠0:=(mem_wordSupp g.r i).mp (g.support.symm ▸ hiJ)
    let y: I→K:=(fun i=>r i/g.r i)*x
    have hy:y∈codeSection H (G a):=by
      obtain ⟨hxH,hxz⟩:=(mem_codeSection H _ _).mp hx
      exact (mem_codeSection H _ _).mpr ⟨g.stable_other r hr x hxH,by intro j hj;change (r j/g.r j)*x j=0;rw [hxz j hj,mul_zero]⟩
    have hy0:y≠0:=by
      intro he
      have hh:=congrFun he i
      exact (mul_ne_zero (div_ne_zero hri hg0) hx0) hh
    have hys:=oneDim_word_support (codeSection H (G a)) (hone a ha) y hy hy0
    rw [activeFiber_section_support H c g.stable] at hys
    have hsub:G a⊆wordSupp r:=by
      intro j hj
      have hh: y j≠0:=(mem_wordSupp y j).mp (hys.symm ▸ hj)
      apply (mem_wordSupp r j).mpr
      intro hz;apply hh;change (r j/g.r j)*x j=0;simp [hz]
    exact (hlarge a ha).trans (Finset.card_le_card hsub)
  have hSmall:∀s∈S,s≠0→(wordSupp s).card≤2→wordSupp s=Jᶜ:=by
    intro s hs hs0 hs2
    have hsub:wordSupp s⊆Jᶜ:=by
      intro i hi
      by_contra hni
      have hiJ:i∈J:=by simpa using hni
      have hsi:s i≠0:=(mem_wordSupp s i).mp hi
      have hg0:g.r i≠0:=(mem_wordSupp g.r i).mp (g.support.symm ▸ hiJ)
      have hiH:i∈bankSupp H:=hJ.symm ▸ hiJ
      let a:=c i
      have ha:a∈E:=Finset.mem_image.mpr ⟨i,hiH,rfl⟩
      have hiG:i∈G a:=Finset.mem_inter.mpr ⟨hiH,(ratioFiber_mem c a i).mpr rfl⟩
      let x:=diagMul g.r s
      have hx:x∈H:=by
        change x∈S*R
        rw [←g.image]
        exact ⟨s,hs,rfl⟩
      let y:=M3Atoms.coordinateProjection (G a) x
      have hy:y∈codeSection H (G a):=(mem_codeSection H _ _).mpr ⟨activeFiber_projection_stable H c g.stable a x hx,by intro j hj;simp [y,M3Atoms.coordinateProjection_apply,hj]⟩
      have hy0:y≠0:=by
        intro hz
        have hh:=congrFun hz i
        exact (mul_ne_zero hg0 hsi) (by simpa [y,x,M3Atoms.coordinateProjection_apply,hiG,diagMul] using hh)
      have hys:=oneDim_word_support (codeSection H (G a)) (hone a ha) y hy hy0
      rw [activeFiber_section_support H c g.stable] at hys
      have hsub:G a⊆wordSupp s:=by
        intro j hj
        have hh:y j≠0:=(mem_wordSupp y j).mp (hys.symm ▸ hj)
        apply (mem_wordSupp s j).mpr
        intro hz
        exact hh (by simp [y,x,M3Atoms.coordinateProjection_apply,hj,diagMul,hz])
      have hC:=Finset.card_le_card hsub
      have hD:=hlarge a ha
      omega
    have hmin:=h.noOneS s hs hs0
    exact Finset.eq_of_subset_of_card_le hsub (by change Jᶜ.card=2 at hJ2;omega)
  have hd:Module.finrank K (codeSection S Jᶜ)=1:=by
    have he:=codeSection_dim_compl S J
    have hs:=h.image_dimension
    change Module.finrank K (codeRestrict S J)=Module.finrank K H at hs
    rw [h.Sdim,hs,hH] at he
    omega
  have hnb:codeSection S Jᶜ≠⊥:=by intro he;rw [he,finrank_bot] at hd;omega
  obtain ⟨s,hs,hs0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hnb
  obtain ⟨hsS,hsZ⟩:=(mem_codeSection S _ _).mp hs
  have hsSupp:wordSupp s⊆Jᶜ:=by intro i hi;by_contra hn;exact (mem_wordSupp s i).mp hi (hsZ i hn)
  have hss:=Finset.card_le_card hsSupp
  refine ⟨hJ2,hJ,hRmin,hSmall,⟨s,hsS,hs0,hSmall s hsS hs0 ?_⟩⟩
  change Jᶜ.card=2 at hJ2
  omega
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.ProductConfig.inactive_pair
#print axioms M3Graph.R09Loc.ProductConfig.product_pair

/- SOURCE R09CyclicCodeTerminal.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem ProductConfig.pair_word_held {A B C S R:Submodule K (I→K)} (h:ProductConfig A B C S R):
    ∃b∈B,b≠0∧wordSupp b=(bankSupp R)ᶜ:=by
  classical
  let N:=laneAnnihilator B
  let J:=bankSupp R
  let H:=S*R
  obtain ⟨hJ2,hJ⟩:=h.inactive_pair
  have hle:H≤codeSection N J:=by
    intro x hx
    refine (mem_codeSection N _ _).mpr ⟨h.product hx,?_⟩
    intro i hi
    exact notMem_bankSupp H i (by simpa [H,J,hJ] using hi) x hx
  have hsec:=Submodule.finrank_mono hle
  have hh:=codeSection_dim_compl N Jᶜ
  rw [compl_compl] at hh
  have hH:Module.finrank K H=2:=h.Hdim_two
  have hN:Module.finrank K N=3:=h.annDim
  have hK:Module.finrank K (codeRestrict N Jᶜ)≤1:=by omega
  have hd:=codeAnn_section_dim N Jᶜ
  rw [show laneAnnihilator N=B from laneAnnihilator_twice B] at hd
  have hK2:Jᶜ.card=2:=hJ2
  have hp:1≤Module.finrank K (codeSection B Jᶜ):=by omega
  have hnb:codeSection B Jᶜ≠⊥:=by intro he;rw [he,finrank_bot] at hp;omega
  obtain ⟨b,hb,hb0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hnb
  obtain ⟨hbB,hbZ⟩:=(mem_codeSection B _ _).mp hb
  have hsub:wordSupp b⊆Jᶜ:=by intro i hi;by_contra hn;exact (mem_wordSupp b i).mp hi (hbZ i hn)
  have hmin:=h.noOneB b hbB hb0
  exact ⟨b,hbB,hb0,Finset.eq_of_subset_of_card_le hsub (by omega)⟩

theorem support_subset_of_zero_product (R:Submodule K (I→K)) (x:I→K)
    (h:∀r∈R,x*r=0):wordSupp x⊆(bankSupp R)ᶜ:=by
  intro i hi
  have hxi: x i≠0:=(mem_wordSupp x i).mp hi
  apply Finset.mem_compl.mpr
  intro hj
  obtain ⟨r,hr,hri⟩:=(mem_bankSupp R i).mp hj
  exact (mul_ne_zero hxi hri) (congrFun (h r hr) i)

/-- The remaining guards are rank-two slice geometry, not an unexplained
term-count premise. They are proved for the explicit zero-shear matrix by
the tensor-to-code bridge. -/
structure ZeroCyclicCodes (B S R:Fin 3→Submodule K (I→K)):Prop where
  localProduct:∀t,ProductConfig (B t) (B (t+1)) (B (t+2)) (S t) (R (t+2))
  pairTransfer:∀t,∀b∈B t,b≠0→(wordSupp b).card=2→b∉R t→
    b∈S t∨(∀r∈R (t+2),b*r=0)
  Sann:∀t,∀s∈S t,s≠0→(wordSupp s).card=2→¬∀r∈R (t+1),s*r=0

/-- Exact cyclic code contradiction. Each local product has the inactive
pair of its R pencil; a rank-two held test transfers that pair to the
preceding R pencil. This forces the forbidden final S annihilation. -/
theorem zero_cyclic_codes_impossible {B S R:Fin 3→Submodule K (I→K)} (h:ZeroCyclicCodes B S R):False:=by
  classical
  have hP (t:Fin 3):ProductPair (S t) (R (t+2)):=(h.localProduct t).product_pair
  have h2 (t:Fin 3):(bankSupp (R t))ᶜ.card=2:=by
    fin_cases t
    · exact (hP 1).two
    · exact (hP 2).two
    · exact (hP 0).two
  have hRmin (t:Fin 3):∀r∈R t,r≠0→3≤(wordSupp r).card:=by
    fin_cases t
    · exact (hP 1).Rmin
    · exact (hP 2).Rmin
    · exact (hP 0).Rmin
  have htransfer (t:Fin 3):(bankSupp (R (t+2)))ᶜ=(bankSupp (R t))ᶜ:=by
    obtain ⟨b,hb,hb0,he⟩:=(h.localProduct t).pair_word_held
    have hb2:(wordSupp b).card=2:=by rw [he,h2]
    have hbR:b∉R (t+1):=by intro hn;have hs:=hRmin (t+1) b hn hb0;omega
    rcases h.pairTransfer (t+1) b hb hb0 hb2 hbR with hs|hr
    · have hsmall:wordSupp b=(bankSupp (R t))ᶜ:=by
        have hh:=(hP (t+1)).smallS b hs hb0 hb2.le
        have hindex:(t+1+2:Fin 3)=t:=by fin_cases t <;>rfl
        simpa [hindex] using hh
      exact he.symm.trans hsmall
    · have hindex:(t+1+2:Fin 3)=t:=by fin_cases t <;>rfl
      rw [hindex] at hr
      have hsub:=support_subset_of_zero_product (R t) b hr
      rw [he] at hsub
      exact Finset.eq_of_subset_of_card_le hsub (by rw [h2,h2])
  have h20:(bankSupp (R 2))ᶜ=(bankSupp (R 0))ᶜ:=htransfer 0
  have h01:(bankSupp (R 0))ᶜ=(bankSupp (R 1))ᶜ:=htransfer 1
  obtain ⟨s,hs,hs0,he⟩:=(hP 0).SsmallExists
  have hsupport:wordSupp s=(bankSupp (R 1))ᶜ:=he.trans (h20.trans h01)
  have hs2:(wordSupp s).card=2:=hsupport ▸ h2 1
  apply h.Sann 0 s hs hs0 hs2
  intro r hr
  funext i
  change s i*r i=0
  by_cases hi:i∈wordSupp s
  · have hnot:i∉bankSupp (R 1):=Finset.mem_compl.mp (hsupport ▸ hi)
    rw [notMem_bankSupp (R 1) i hnot r hr,mul_zero]
  · have hs0:s i=0:=by by_contra hn;exact hi ((mem_wordSupp s i).mpr hn)
    rw [hs0,zero_mul]
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.ProductConfig.pair_word_held
#print axioms M3Graph.R09Loc.zero_cyclic_codes_impossible
