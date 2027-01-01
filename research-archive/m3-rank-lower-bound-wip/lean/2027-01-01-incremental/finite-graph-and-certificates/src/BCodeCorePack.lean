import RegularTwoValueGrowth
import ConductorGeometry
import ConductorSupportGeneric
import MMRank.ConnectivityCost


/- SOURCE R09CodeSupport.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
noncomputable def wordSupp (x:I→K):Finset I := by
  classical
  exact Finset.univ.filter fun i=>x i≠0
noncomputable def bankSupp (B:Submodule K (I→K)):Finset I := by
  classical
  exact Finset.univ.filter fun i=>∃x∈B,x i≠0

theorem mem_wordSupp (x:I→K) (i:I):i∈wordSupp x↔x i≠0 := by
  classical
  simp [wordSupp]
theorem mem_bankSupp (B:Submodule K (I→K)) (i:I):i∈bankSupp B↔∃x∈B,x i≠0 := by
  classical
  simp [bankSupp]
theorem notMem_bankSupp (B:Submodule K (I→K)) (i:I) (h:i∉bankSupp B):∀x∈B,x i=0:=by
  intro x hx
  by_contra hn
  exact h ((mem_bankSupp B i).mpr ⟨x,hx,hn⟩)
theorem wordSupp_subset_bankSupp (B:Submodule K (I→K)) (x:I→K) (hx:x∈B):wordSupp x⊆bankSupp B:=by
  intro i hi;exact (mem_bankSupp B i).mpr ⟨x,hx,(mem_wordSupp x i).mp hi⟩

def codeRestrict (B:Submodule K (I→K)) (L:Finset I):Submodule K (L→K):=B.map (supportRestrict L)
def codeSection (B:Submodule K (I→K)) (L:Finset I):Submodule K (I→K):=MMRank.coordinateSection K B (↑L:Set I)
theorem mem_codeSection (B:Submodule K (I→K)) (L:Finset I) (x:I→K):
    x∈codeSection B L↔x∈B∧∀i∉L,x i=0:=by simp [codeSection]

theorem codeSection_eq_image_extend (B:Submodule K (I→K)) (L:Finset I):
    codeSection B L=(B.comap (wordExtend L)).map (wordExtend L):=by
  apply le_antisymm
  · intro x hx
    obtain ⟨hx,hz⟩:=(mem_codeSection B L x).mp hx
    have he:wordExtend L (supportRestrict L x)=x:=by
      funext i;by_cases hi:i∈L <;>simp [wordExtend,supportRestrict,hi,hz]
    exact ⟨supportRestrict L x,by change wordExtend L (supportRestrict L x) ∈ B; rw [he]; exact hx,he⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (mem_codeSection B L _).mpr ⟨hx,by intro i hi;simp [wordExtend,hi]⟩

theorem codeAnn_comap (B:Submodule K (I→K)) (L:Finset I):
    (laneAnnihilator B).comap (wordExtend L)=laneAnnihilator (codeRestrict B L):=by
  ext x
  change wordExtend L x∈laneAnnihilator B↔x∈laneAnnihilator (codeRestrict B L)
  rw [show (wordExtend L x∈laneAnnihilator B)↔∀y∈B,dotProduct (wordExtend L x) y=0 from Submodule.mem_dualAnnihilator _,
      show (x∈laneAnnihilator (codeRestrict B L))↔∀y∈codeRestrict B L,dotProduct x y=0 from Submodule.mem_dualAnnihilator _]
  constructor
  · rintro h _ ⟨y,hy,rfl⟩
    rw [←dotProduct_extend_restrict]
    exact h y hy
  · intro h y hy
    rw [dotProduct_extend_restrict]
    exact h (supportRestrict L y) ⟨y,hy,rfl⟩

theorem codeAnn_section_dim (B:Submodule K (I→K)) (L:Finset I):
    Module.finrank K (codeSection (laneAnnihilator B) L)+Module.finrank K (codeRestrict B L)=L.card:=by
  rw [codeSection_eq_image_extend,codeAnn_comap]
  rw [←(Submodule.equivMapOfInjective (wordExtend L) (wordExtend_injective L) (laneAnnihilator (codeRestrict B L))).finrank_eq]
  simpa using laneAnnihilator_finrank (codeRestrict B L)

theorem codeSection_dim_compl (B:Submodule K (I→K)) (L:Finset I):
    Module.finrank K (codeSection B Lᶜ)+Module.finrank K (codeRestrict B L)=Module.finrank K B:=by
  let R: B→ₗ[K] (L→K):=(supportRestrict L).comp B.subtype
  have hr:R.range=codeRestrict B L:=by rw [LinearMap.range_comp,Submodule.range_subtype] <;>rfl
  have hk:R.ker.map B.subtype=codeSection B Lᶜ:=by
    ext x;constructor
    · rintro ⟨v,hv,rfl⟩
      refine (mem_codeSection B Lᶜ _).mpr ⟨v.property,?_⟩
      intro i hi
      have hI:i∈L:=by simpa using hi
      have hh:=congrFun (LinearMap.mem_ker.mp hv) ⟨i,hI⟩
      exact hh
    · intro hx
      obtain ⟨hx,hz⟩:=(mem_codeSection B Lᶜ x).mp hx
      refine ⟨⟨x,hx⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
      funext i
      exact hz i (by simp [i.property])
  have he:Module.finrank K R.ker=Module.finrank K (codeSection B Lᶜ):=by
    rw [←hk]
    exact (Submodule.equivMapOfInjective B.subtype B.injective_subtype R.ker).finrank_eq
  have hh:=LinearMap.finrank_range_add_finrank_ker R
  rw [hr,he] at hh
  omega

theorem full_generic_word (B:Submodule K (I→K)):
    ∃x∈B,wordSupp x=bankSupp B:=by
  obtain ⟨x,hx⟩:=exists_full_support_word B
  refine ⟨x.val,x.property,Finset.Subset.antisymm (wordSupp_subset_bankSupp B _ x.property) ?_⟩
  intro i hi
  obtain ⟨y,hy,hyi⟩:=(mem_bankSupp B i).mp hi
  exact (mem_wordSupp x.val i).mpr (hx ⟨y,hy⟩ i hyi)

theorem bankSupp_product (S R:Submodule K (I→K)):
    bankSupp (S*R)=bankSupp S∩bankSupp R:=by
  ext i
  simp only [Finset.mem_inter,mem_bankSupp]
  constructor
  · rintro ⟨x,hx,hxi⟩
    refine ⟨?_,?_⟩
    · by_contra hn
      apply hxi
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro s hs r hr
        change s i*r i=0
        have hs0:s i=0:=by by_contra hz;exact hn ⟨s,hs,hz⟩
        simp [hs0]
      · intro a b ha hb;simpa [Pi.add_apply,ha,hb]
    · by_contra hn
      apply hxi
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro s hs r hr
        change s i*r i=0
        have hr0:r i=0:=by by_contra hz;exact hn ⟨r,hr,hz⟩
        simp [hr0]
      · intro a b ha hb;simpa [Pi.add_apply,ha,hb]
  · rintro ⟨⟨s,hs,hsi⟩,⟨r,hr,hri⟩⟩
    exact ⟨s*r,Submodule.mul_mem_mul hs hr,mul_ne_zero hsi hri⟩
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.codeAnn_section_dim
#print axioms M3Graph.R09Loc.codeSection_dim_compl
#print axioms M3Graph.R09Loc.bankSupp_product

/- SOURCE R09DiagFibres.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
noncomputable def ratioFiber (c:I→K) (lam:K):Finset I := by
  classical
  exact Finset.univ.filter fun i=>c i=lam

theorem ratioFiber_mem (c:I→K) (lam:K) (i:I):i∈ratioFiber c lam↔c i=lam := by
  classical
  simp [ratioFiber]

/-- If a finite-dimensional word space is stable by a single diagonal
multiplier, it is stable by every exact value-fibre projector. -/
theorem ratioFiber_stable (H:Submodule K (I→K)) (c:I→K)
    (hc:∀x∈H,c*x∈H) (lam:K) (x:I→K) (hx:x∈H):
    M3Atoms.coordinateProjection (ratioFiber c lam) x∈H:=by
  classical
  let E:Finset K:=(Finset.univ.image c).erase lam
  let f:K→I→K:=fun μ i=>(c i-μ)/(lam-μ)
  have hf (μ:K) (y:I→K) (hy:y∈H):f μ*y∈H:=by
    have he:f μ*y=(lam-μ)⁻¹•(c*y-μ•y):=by
      funext i
      simp [f,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
      ring
    rw [he]
    exact H.smul_mem _ (H.sub_mem (hc y hy) (H.smul_mem μ hy))
  have hprod (L:Finset K):(∏ μ∈L,f μ)*x∈H:=by
    induction L using Finset.induction_on with
    | empty=>simpa using hx
    | @insert μ L hn ih=>
      rw [Finset.prod_insert hn,mul_assoc]
      exact hf μ _ ih
  have he:(∏ μ∈E,f μ)*x=M3Atoms.coordinateProjection (ratioFiber c lam) x:=by
    funext i
    rw [M3Atoms.coordinateProjection_apply,Pi.mul_apply,Finset.prod_apply]
    simp only [ratioFiber_mem]
    split_ifs with hi
    · have hp:(∏ μ∈E,f μ i)=1:=by
        apply Finset.prod_eq_one
        intro μ hm
        have hn:μ≠lam:=(Finset.mem_erase.mp hm).1
        simp [f,hi,sub_ne_zero.mpr hn.symm]
      simp [hp]
    · have hm:c i∈E:=Finset.mem_erase.mpr ⟨hi,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
      have hp:(∏ μ∈E,f μ i)=0:=Finset.prod_eq_zero hm (by simp [f])
      simp [hp]
  rw [←he]
  exact hprod E

/-- Nonzero sections of a multiplier-stable word space partition its active
coordinates; their dimensions add exactly. -/
theorem ratioFiber_sum_dimension [DecidableEq K] (H:Submodule K (I→K)) (c:I→K)
    (hc:∀x∈H,c*x∈H):
    ∑ lam ∈ (Finset.univ.image c),Module.finrank K (codeSection H (ratioFiber c lam))=Module.finrank K H:=by
  classical
  let E:Finset K:=Finset.univ.image c
  let B:=↥E
  let G:B→Set I:=fun lam=>↑(ratioFiber c lam.val)
  have hd:Pairwise (fun a b:B=>Disjoint (G a) (G b)):=by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro i hi hj
    have ha: c i=a.val:=(ratioFiber_mem c a.val i).mp hi
    have hb: c i=b.val:=(ratioFiber_mem c b.val i).mp hj
    exact hab (Subtype.ext (ha.symm.trans hb))
  have hcover:∀i:I,∃lam:B,i∈G lam:=by
    intro i
    refine ⟨⟨c i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,?_⟩
    exact (ratioFiber_mem c (c i) i).mpr rfl
  have hstable (lam:B) (x:I→K) (hx:x∈H):MMRank.coordinateProjection K (G lam) x∈H:=by
    have he:MMRank.coordinateProjection K (G lam) x=M3Atoms.coordinateProjection (ratioFiber c lam.val) x:=by
      funext i
      by_cases hi:i∈ratioFiber c lam.val <;>simp [G,MMRank.coordinateProjection_apply,Set.indicator,M3Atoms.coordinateProjection_apply,hi]
    rw [he]
    exact ratioFiber_stable H c hc lam.val x hx
  have hh:=MMRank.finrank_iSup_eq_sum_of_iSupIndep (fun lam:B=>MMRank.coordinateSection K H (G lam))
    (MMRank.coordinateSections_iSupIndep H G hd)
  rw [MMRank.coordinateSections_iSup_eq H G hd hcover hstable] at hh
  change Module.finrank K H=∑ lam:B,Module.finrank K (codeSection H (ratioFiber c lam.val)) at hh
  rw [Finset.sum_subtype E (fun _=>Iff.rfl)]
  exact hh.symm
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.ratioFiber_stable
#print axioms M3Graph.R09Loc.ratioFiber_sum_dimension

/- SOURCE R09CodeCapacity.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
/-- Pure code conditions; the tensor-to-code bridge proves each of these
from literal slices and the explicit rank-two locus. -/
def NoOne (B:Submodule K (I→K)):Prop:=∀x∈B,x≠0→2≤(wordSupp x).card
def NoTwoThree (B:Submodule K (I→K)):Prop:=∀L:Finset I,L.card≤3→Module.finrank K (codeSection B L)≤1

theorem wordSupp_single (i:I):wordSupp (Pi.single i (1:K))={i}:=by
  classical
  ext j
  simp [mem_wordSupp,Pi.single_apply,eq_comm]

theorem codeAnn_full_of_noOne (B:Submodule K (I→K)) (hB:NoOne B):bankSupp (laneAnnihilator B)=Finset.univ:=by
  classical
  apply Finset.eq_univ_of_forall
  intro i
  by_contra hn
  have hz:=notMem_bankSupp (laneAnnihilator B) i hn
  have h:Pi.single i (1:K)∈laneAnnihilator (laneAnnihilator B):=by
    apply (Submodule.mem_dualAnnihilator (dotLin (Pi.single i (1:K)))).mpr
    intro x hx
    simpa [dotLin] using hz x hx
  rw [laneAnnihilator_twice] at h
  have h1:=hB _ h (by intro he;have hh:=congrFun he i;simp at hh)
  rw [wordSupp_single,Finset.card_singleton] at h1
  omega

theorem codeSection_zero_of_noOne (B:Submodule K (I→K)) (hB:NoOne B) (L:Finset I) (hL:L.card≤1):
    codeSection B L=⊥:=by
  apply (codeSection B L).eq_bot_iff.mpr
  intro x hx
  obtain ⟨hx,hz⟩:=(mem_codeSection B L x).mp hx
  by_contra hn
  have hcard:=hB x hx hn
  have hsub:wordSupp x⊆L:=by intro i hi;by_contra hn';exact (mem_wordSupp x i).mp hi (hz i hn')
  have hh:=Finset.card_le_card hsub
  omega

theorem codeSection_mono_sets (B:Submodule K (I→K)) {L M:Finset I} (h:L⊆M):codeSection B L≤codeSection B M:=by
  intro x hx
  obtain ⟨hx,hz⟩:=(mem_codeSection B L x).mp hx
  exact (mem_codeSection B M x).mpr ⟨hx,fun i hi=>hz i (fun hi' =>hi (h hi'))⟩

theorem codeRestrict_dim_mono (B:Submodule K (I→K)) {L M:Finset I} (h:L⊆M):
    Module.finrank K (codeRestrict B L)≤Module.finrank K (codeRestrict B M):=by
  classical
  have hh:=codeSection_dim_compl B L
  have hg:=codeSection_dim_compl B M
  have hs:Lᶜ⊇Mᶜ:=Finset.compl_subset_compl.mpr h
  have hd:=Submodule.finrank_mono (codeSection_mono_sets B hs)
  omega

theorem codeRestrict_dim_le (B:Submodule K (I→K)) (L:Finset I):Module.finrank K (codeRestrict B L)≤L.card:=by
  have h:=Submodule.finrank_le (codeRestrict B L)
  simpa [Module.finrank_pi] using h

theorem dual_restriction_rank_one_cap (B:Submodule K (I→K)) (hB:NoTwoThree B) (L:Finset I)
    (hL:Module.finrank K (codeRestrict (laneAnnihilator B) L)≤1):L.card≤2:=by
  by_contra hn
  obtain ⟨Z,hZ,hcard⟩:=Finset.exists_subset_card_eq (show 3≤L.card by omega)
  have hle:Module.finrank K (codeRestrict (laneAnnihilator B) Z)≤1:=(codeRestrict_dim_mono _ hZ).trans hL
  have hh:=codeAnn_section_dim (laneAnnihilator B) Z
  rw [laneAnnihilator_twice] at hh
  have hsec:=hB Z (by omega)
  omega

theorem bankSupp_mono {A B:Submodule K (I→K)} (h:A≤B):bankSupp A⊆bankSupp B:=by
  intro i hi
  obtain ⟨x,hx,hxi⟩:=(mem_bankSupp A i).mp hi
  exact (mem_bankSupp B i).mpr ⟨x,h hx,hxi⟩

theorem section_supported_rank (B:Submodule K (I→K)) (L:Finset I) (hB:bankSupp B⊆L):codeSection B L=B:=by
  apply le_antisymm inf_le_left
  intro x hx
  refine (mem_codeSection B L x).mpr ⟨hx,?_⟩
  intro i hi
  exact notMem_bankSupp B i (fun hj=>hi (hB hj)) x hx

theorem diagMul_support_rank (S:Submodule K (I→K)) (r:I→K) (J:Finset I) (hJ:wordSupp r=J):
    Module.finrank K (S.map (diagMul r))=Module.finrank K (codeRestrict S J):=by
  have h0:∀i∉J,r i=0:=by
    intro i hi
    by_contra hn
    exact hi (hJ ▸ (mem_wordSupp r i).mpr hn)
  have h1:∀i∈J,r i≠0:=by intro i hi;exact (mem_wordSupp r i).mp (hJ.symm ▸ hi)
  let D: (J→K)→ₗ[K](J→K):=diagMul (supportRestrict J r)
  have hD:Function.Injective D:=by
    intro x y he
    funext i
    exact mul_left_cancel₀ (h1 i i.property) (congrFun he i)
  have he:diagMul r=(wordExtend J).comp (D.comp (supportRestrict J)):=by
    ext x i
    by_cases hi:i∈J <;>simp [diagMul,D,wordExtend,supportRestrict,hi,h0]
  rw [he,Submodule.map_comp,Submodule.map_comp]
  change Module.finrank K (((codeRestrict S J).map D).map (wordExtend J))=Module.finrank K (codeRestrict S J)
  rw [←(Submodule.equivMapOfInjective (wordExtend J) (wordExtend_injective J) ((codeRestrict S J).map D)).finrank_eq]
  exact (Submodule.equivMapOfInjective D hD (codeRestrict S J)).finrank_eq.symm

theorem product_rank_lower_restriction (S R:Submodule K (I→K)):
    Module.finrank K (codeRestrict S (bankSupp R))≤Module.finrank K (S*R):=by
  obtain ⟨r,hr,hJ⟩:=full_generic_word R
  rw [←diagMul_support_rank S r _ hJ]
  apply Submodule.finrank_mono
  rintro _ ⟨s,hs,rfl⟩
  change r*s∈S*R
  simpa only [mul_comm] using (Submodule.mul_mem_mul hs hr : s*r∈S*R)
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.codeAnn_full_of_noOne
#print axioms M3Graph.R09Loc.dual_restriction_rank_one_cap
#print axioms M3Graph.R09Loc.product_rank_lower_restriction

/- SOURCE R09CodeTriplePair.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
/-- A two-dimensional section on at most three coordinates in a code
without singleton words must be exactly the full-support pair-ray plane. -/
theorem twoDim_section_pair_word (B:Submodule K (I→K)) (hB:NoOne B) (L:Finset I) (hL:L.card≤3)
    (hd:2≤Module.finrank K (codeSection B L)) (i:I) (hi:i∈L):
    ∃x∈codeSection B L,x≠0∧wordSupp x=L.erase i:=by
  classical
  let P:=codeSection B L
  change 2≤Module.finrank K P at hd
  have hdim:=codeSection_dim_compl P ({i}:Finset I)
  have hcap:=codeRestrict_dim_le P ({i}:Finset I)
  simp only [Finset.card_singleton] at hcap
  have hsec:1≤Module.finrank K (codeSection P ({i}:Finset I)ᶜ):=by omega
  have hnb:codeSection P ({i}:Finset I)ᶜ≠⊥:=by intro he;rw [he,finrank_bot] at hsec;omega
  obtain ⟨x,hx,hx0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hnb
  obtain ⟨hxP,hzi⟩:=(mem_codeSection P _ x).mp hx
  obtain ⟨hxB,hzL⟩:=(mem_codeSection B L x).mp hxP
  have hsub:wordSupp x⊆L.erase i:=by
    intro j hj
    apply Finset.mem_erase.mpr
    refine ⟨?_,?_⟩
    · intro he;subst j;exact (mem_wordSupp x i).mp hj (hzi i (by simp))
    · by_contra hn;exact (mem_wordSupp x j).mp hj (hzL j hn)
  have hmin:=hB x hxB hx0
  have hcar:(L.erase i).card≤2:=by rw [Finset.card_erase_of_mem hi];omega
  exact ⟨x,hxP,hx0,Finset.eq_of_subset_of_card_le hsub (by omega)⟩

theorem twoDim_section_three_card (B:Submodule K (I→K)) (hB:NoOne B) (L:Finset I) (hL:L.card≤3)
    (hd:2≤Module.finrank K (codeSection B L)):L.card=3:=by
  classical
  have hne:L.Nonempty:=by
    by_contra hn
    have he:L=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    have hz:=codeSection_zero_of_noOne B hB L (by simp [he])
    rw [hz,finrank_bot] at hd
    omega
  obtain ⟨i,hi⟩:=hne
  obtain ⟨x,hx,hx0,he⟩:=twoDim_section_pair_word B hB L hL hd i hi
  have hcard:=hB x ((mem_codeSection B L x).mp hx).1 hx0
  rw [he,Finset.card_erase_of_mem hi] at hcard
  omega

theorem wordSupp_smul_eq (x:I→K) (lam:K) (hlam:lam≠0):wordSupp (lam•x)=wordSupp x:=by
  classical
  ext i
  simp [mem_wordSupp,Pi.smul_apply,smul_eq_mul,hlam]

structure TriplePairWords (B:Submodule K (I→K)) (L:Finset I) where
  x:I→K
  y:I→K
  hx:x∈B
  hy:y∈B
  x0:x≠0
  y0:y≠0
  independent:∀lam:K,y≠lam•x
  xSmall:(wordSupp x).card≤2
  ySmall:(wordSupp y).card≤2
  sumSmall:(wordSupp (x+y)).card≤2
  xSupp:wordSupp x⊆L
  ySupp:wordSupp y⊆L

theorem twoDim_section_triple_pairs (B:Submodule K (I→K)) (hB:NoOne B) (L:Finset I) (hL:L.card≤3)
    (hd:2≤Module.finrank K (codeSection B L)):Nonempty (TriplePairWords B L):=by
  classical
  have hcard:=twoDim_section_three_card B hB L hL hd
  obtain ⟨i,j,k,hij,hik,hjk,he⟩:=Finset.card_eq_three.mp hcard
  have hi:i∈L:=by simp [he]
  have hj:j∈L:=by simp [he]
  obtain ⟨x,hx,hx0,hxs⟩:=twoDim_section_pair_word B hB L hL hd i hi
  obtain ⟨y,hy,hy0,hys⟩:=twoDim_section_pair_word B hB L hL hd j hj
  have hxi:x i=0:=by
    by_contra hn
    have hh: i∈L.erase i:=hxs ▸ (mem_wordSupp x i).mpr hn
    simp at hh
  have hxk:x k≠0:=(mem_wordSupp x k).mp (hxs.symm ▸ (by simp [he,hik.symm,hjk.symm]))
  have hyk:y k≠0:=(mem_wordSupp y k).mp (hys.symm ▸ (by simp [he,hjk.symm,hik.symm]))
  have hyi:y i≠0:=(mem_wordSupp y i).mp (hys.symm ▸ (by simp [he,hij]))
  let u:=y k•x
  let v:=(-x k)•y
  have hu:u∈B:=B.smul_mem _ ((mem_codeSection B L x).mp hx).1
  have hv:v∈B:=B.smul_mem _ ((mem_codeSection B L y).mp hy).1
  have hu0:u≠0:=by intro h0;exact (mul_ne_zero hyk hxk) (congrFun h0 k)
  have hv0:v≠0:=by intro h0;exact (mul_ne_zero (neg_ne_zero.mpr hxk) hyk) (congrFun h0 k)
  have huSupp:wordSupp u=L.erase i:=(wordSupp_smul_eq x (y k) hyk).trans hxs
  have hvSupp:wordSupp v=L.erase j:=(wordSupp_smul_eq y (-x k) (neg_ne_zero.mpr hxk)).trans hys
  have hind:∀lam:K,v≠lam•u:=by
    intro lam h0
    have hh:=congrFun h0 i
    change (-x k)*y i=lam*(y k*x i) at hh
    rw [hxi,mul_zero,mul_zero] at hh
    exact (mul_ne_zero (neg_ne_zero.mpr hxk) hyi) hh
  have hsum:wordSupp (u+v)⊆L.erase k:=by
    intro a ha
    apply Finset.mem_erase.mpr
    refine ⟨?_,?_⟩
    · intro he;subst a
      apply (mem_wordSupp (u+v) k).mp ha
      change y k*x k+(-x k)*y k=0
      ring
    · by_contra hn
      have hx0':x a=0:=((mem_codeSection B L x).mp hx).2 a hn
      have hy0':y a=0:=((mem_codeSection B L y).mp hy).2 a hn
      exact (mem_wordSupp (u+v) a).mp ha (by simp [u,v,Pi.add_apply,Pi.smul_apply,hx0',hy0'])
  have hs:=Finset.card_le_card hsum
  have hk:k∈L:=by simp [he]
  rw [Finset.card_erase_of_mem hk,hcard] at hs
  refine ⟨⟨u,v,hu,hv,hu0,hv0,hind,?_,?_,hs,?_,?_⟩⟩
  · rw [huSupp,Finset.card_erase_of_mem hi,hcard]
  · rw [hvSupp,Finset.card_erase_of_mem hj,hcard]
  · rw [huSupp];exact Finset.erase_subset _ _
  · rw [hvSupp];exact Finset.erase_subset _ _
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.twoDim_section_triple_pairs
