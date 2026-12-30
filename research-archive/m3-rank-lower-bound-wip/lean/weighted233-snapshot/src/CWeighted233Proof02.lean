import CWeighted233Proof01
import ActualAtoms
import ExactPlaneEight
import NativeProjectionMinimum
import CapacityIntegration
import FullPointFourCapacity
import NativePointbankMass
import NativeFourMixed
import AtomReciprocity

/-! Canonical source body: Weighted233RankOne -/

/-! The entry-weighted selector is genuinely rank one on a singleton
side, or on a common principal two-coordinate pair. This is the
physical outer test used by the support exclusions. -/
namespace M3Weighted233
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

theorem Hmat_ne_zero (a:K) (ha:a≠0) (r s:Fin 3):Hmat a r s≠0:=by
  intro hz;have he:=Nmat_Hmat a ha r s
  rw [hz,mul_zero] at he
  exact zero_ne_one he

theorem principal_cross (a:K) (ha:a≠0) (i j r s:Fin 3)
    (hr:r=i∨r=j) (hs:s=i∨s=j):
    Hmat a r s*Hmat a i i=Hmat a r i*Hmat a i s:=by
  rcases hr with hr|hr <;>rcases hs with hs|hs
  · rw [hr,hs]
  · rw [hr,hs] <;>ring
  · rw [hr,hs]
  · rw [hr,hs] <;> rw [mul_comm (Hmat a j j),principal_mask a ha i j] <;>ring

theorem testOf_singletonU (C:Chart K) (u v:Vec3 K) (h:Fin 3)
    (hu:singletonVec u h):
    C.testOf (dyad u v)=
      dyad (Binv.mulVec (basisE h)) (fun s=>(1+C.P.a)*u h*Hmat C.P.a h s*v s):=by
  have he:((1+C.P.a) • C.inverseWeightedMatrix (dyad u v))=
      dyad (basisE h) (fun s=>(1+C.P.a)*u h*Hmat C.P.a h s*v s):=by
    ext r s
    simp only [Matrix.smul_apply,smul_eq_mul,Chart.inverseWeightedMatrix,dyad,Matrix.vecMulVec_apply]
    by_cases hr:r=h
    · subst r;simp [dyad,basisE,Matrix.vecMulVec_apply];ring
    · simp [dyad,basisE,hr,Matrix.vecMulVec_apply,hu.2 r hr]
  unfold Chart.testOf
  rw [he,dyad,Matrix.mul_vecMulVec]
  rfl

theorem testOf_singletonV (C:Chart K) (u v:Vec3 K) (h:Fin 3)
    (hv:singletonVec v h):
    C.testOf (dyad u v)=
      dyad (Binv.mulVec (fun r=>(1+C.P.a)*u r*Hmat C.P.a r h*v h)) (basisE h):=by
  have he:((1+C.P.a) • C.inverseWeightedMatrix (dyad u v))=
      dyad (fun r=>(1+C.P.a)*u r*Hmat C.P.a r h*v h) (basisE h):=by
    ext r s
    simp only [Matrix.smul_apply,smul_eq_mul,Chart.inverseWeightedMatrix,dyad,Matrix.vecMulVec_apply]
    by_cases hs:s=h
    · subst s;simp [dyad,basisE,Matrix.vecMulVec_apply];ring
    · simp [dyad,basisE,hs,Matrix.vecMulVec_apply,hv.2 s hs]
  unfold Chart.testOf
  rw [he,dyad,Matrix.mul_vecMulVec]
  rfl

/-- Both sides confined to the same coordinate pair, however the
individual support may be smaller. The outer factors below are literal,
not a rank assertion inferred merely from a determinant. -/
theorem testOf_principal_pair (C:Chart K) (ha:C.P.a≠0)
    (u v:Vec3 K) (i j:Fin 3)
    (hu:∀ r : Fin 3, r ≠ i → r ≠ j → u r=0) (hv:∀ s : Fin 3, s ≠ i → s ≠ j → v s=0):
    C.testOf (dyad u v)=dyad
      (Binv.mulVec (fun r=>Hmat C.P.a r i*u r))
      (fun s=>(1+C.P.a)*(Hmat C.P.a i i)⁻¹*Hmat C.P.a i s*v s):=by
  have he:((1+C.P.a) • C.inverseWeightedMatrix (dyad u v))=
      dyad (fun r=>Hmat C.P.a r i*u r)
        (fun s=>(1+C.P.a)*(Hmat C.P.a i i)⁻¹*Hmat C.P.a i s*v s):=by
    ext r s
    simp only [Matrix.smul_apply,smul_eq_mul,Chart.inverseWeightedMatrix,dyad,Matrix.vecMulVec_apply]
    by_cases hr:r=i∨r=j
    · by_cases hs:s=i∨s=j
      · have hh:=principal_cross C.P.a ha i j r s hr hs
        have hn:=Hmat_ne_zero C.P.a ha i i
        change (1+C.P.a)*(Hmat C.P.a r s*(u r*v s))=
          (Hmat C.P.a r i*u r)*((1+C.P.a)*(Hmat C.P.a i i)⁻¹*Hmat C.P.a i s*v s)
        field_simp [hn]
        linear_combination ((1+C.P.a)*u r*v s)*hh
      · push_neg at hs
        simp [dyad,Matrix.vecMulVec_apply,hv s hs.1 hs.2]
    · push_neg at hr
      simp [dyad,Matrix.vecMulVec_apply,hu r hr.1 hr.2]
  unfold Chart.testOf
  rw [he,dyad,Matrix.mul_vecMulVec]
  rfl

#print axioms Hmat_ne_zero
#print axioms principal_cross
#print axioms testOf_singletonU
#print axioms testOf_singletonV
#print axioms testOf_principal_pair
end M3Weighted233

/-! Canonical source body: Weighted233NoNewA -/
namespace M3Weighted233
open M3Foundation M3Atoms M3Native
variable {K:Type*} [Field K]
/-- The normalized chart still accounts for every actual A station.
This is proved from physical numbering, not assumed in the terminal. -/
def Chart.noAUnknown (C:Chart K):Prop:=
  ∀G:Finset Slots,CAtom C.tape.rotate G→∀j:Fin 9,2≤j.val→ resSlot j∉G
end M3Weighted233

/-! Canonical source body: Weighted233Support -/

/-! Exact support of every dual weighted selector. The rank-one small
support obstruction is universal for exact length21 and the actual
A-atom exhaustion, with no arbitrary four-span bound. -/
namespace M3Weighted233
open M3Foundation M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators Classical
variable {K:Type*} [Field K] [IsAlgClosed K]

noncomputable def Chart.actA (C:Chart K) (j:Fin 9):Finset Slots :=
  activeSlice C.tape.rotate (C.selector j)

theorem triScale_ne (P:Params K) (ha:P.a≠0) (j:Fin 6):P.triScale j≠0:=by
  fin_cases j <;>simp [Params.triScale,ha]

theorem actA_res (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j k:Fin 9):resSlot k∈C.actA j↔k=j:=by
  classical
  simp only [Chart.actA,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  change C.tape.alpha (C.selector j) (resSlot k)≠0↔k=j
  rw [selector_coeff C hT ha ha1]
  split <;>simp_all

theorem actA_tri (C:Chart K) (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (l:Fin 6):
    triSlot l∈C.actA j↔C.uvec j (C.P.triH l)≠0∧C.vvec j (C.P.triI l)≠0:=by
  classical
  simp only [Chart.actA,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  change C.tape.alpha (C.selector j) (triSlot l)≠0↔_
  rw [tri_selector_alpha]
  simp [mul_ne_zero_iff,triScale_ne C.P ha,ha1,Hmat_ne_zero C.P.a ha]

theorem actA_bsolo (C:Chart K) (ha1:1+C.P.a≠0) (j:Fin 9) (l:Fin 3):
    bSlot l∈C.actA j↔C.uvec j l≠0∧C.P.g (C.vvec j) l≠0:=by
  classical
  simp only [Chart.actA,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  change C.tape.alpha (C.selector j) (bSlot l)≠0↔_
  rw [b_selector_alpha]
  simp [mul_ne_zero_iff,ha1]
theorem actA_csolo (C:Chart K) (ha1:1+C.P.a≠0) (j:Fin 9) (l:Fin 3):
    cSlot l∈C.actA j↔C.vvec j l≠0∧C.P.f (C.uvec j) l≠0:=by
  classical
  simp only [Chart.actA,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  change C.tape.alpha (C.selector j) (cSlot l)≠0↔_
  rw [c_selector_alpha]
  simp [mul_ne_zero_iff,ha1]

theorem card_univ_filter_sum {A B:Type*} [Fintype A] [Fintype B] (p:A⊕B→Prop)
    [DecidablePred p]:
    (Finset.univ.filter p).card=(Finset.univ.filter (fun a:A=>p (Sum.inl a))).card+
      (Finset.univ.filter (fun b:B=>p (Sum.inr b))).card:=by
  classical
  have he:Finset.univ.filter p=
      (Finset.univ.filter (fun a:A=>p (Sum.inl a))).disjSum (Finset.univ.filter (fun b:B=>p (Sum.inr b))) := by
    ext x;cases x <;>simp
  rw [he,Finset.card_disjSum]

theorem actA_count (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) :
    (C.actA j).card=1+
      (Finset.univ.filter fun l:Fin 6=>C.uvec j (C.P.triH l)≠0∧C.vvec j (C.P.triI l)≠0).card+
      (Finset.univ.filter fun l:Fin 3=>C.uvec j l≠0∧C.P.g (C.vvec j) l≠0).card+
      (Finset.univ.filter fun l:Fin 3=>C.vvec j l≠0∧C.P.f (C.uvec j) l≠0).card:=by
  classical
  let G:=C.actA j
  have he:G=Finset.univ.filter (fun l:Slots=>l∈G):=by ext l;simp
  have hres:(Finset.univ.filter fun k:Fin 9=>resSlot k∈G)={j}:=by
    ext k
    simp [G,actA_res C hT ha ha1 j k]
  have htri:(Finset.univ.filter fun k:Fin 6=>triSlot k∈G)=
      Finset.univ.filter (fun k:Fin 6=>C.uvec j (C.P.triH k)≠0∧C.vvec j (C.P.triI k)≠0):=by
    ext k
    simp [G,actA_tri C ha ha1 j k]
  have hb:(Finset.univ.filter fun k:Fin 3=>bSlot k∈G)=
      Finset.univ.filter (fun k:Fin 3=>C.uvec j k≠0∧C.P.g (C.vvec j) k≠0):=by
    ext k; simp [G,actA_bsolo C ha1 j k]
  have hc:(Finset.univ.filter fun k:Fin 3=>cSlot k∈G)=
      Finset.univ.filter (fun k:Fin 3=>C.vvec j k≠0∧C.P.f (C.uvec j) k≠0):=by
    ext k; simp [G,actA_csolo C ha1 j k]
  change G.card=_
  rw [he,card_univ_filter_sum,card_univ_filter_sum,card_univ_filter_sum]
  change (Finset.univ.filter fun k:Fin 6=>triSlot k∈G).card+
    ((Finset.univ.filter fun k:Fin 9=>resSlot k∈G).card+
      ((Finset.univ.filter fun k:Fin 3=>bSlot k∈G).card+
        (Finset.univ.filter fun k:Fin 3=>cSlot k∈G).card))=_
  rw [hres,htri,hb,hc,Finset.card_singleton]
  omega

theorem selector_nonzero (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9):C.selector j≠0:=by
  intro hz
  have he:=selector_coeff C hT ha ha1 j j
  rw [hz] at he
  simp [MatrixTape.alpha,MatrixTape.gamma] at he

theorem selector_rankone_small_forbidden (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hc:C.noAUnknown) (j:Fin 9)
    (hj:2≤j.val) (q p:Vec3 K) (he:C.selector j=dyad q p)
    (hsmall:(C.actA j).card≤4):False:=by
  classical
  have hq:q≠0:=by intro hz;apply selector_nonzero C hT ha ha1 j;rw [he,hz];simp [dyad]
  have hp:p≠0:=by intro hz;apply selector_nonzero C hT ha ha1 j;rw [he,hz];simp [dyad]
  let G:=C.actA j
  have h3:=rankOne_support_mass_U hT.rotate q p hq hp
  change 3≤Module.finrank K (activeU C.tape.rotate (activeSlice C.tape.rotate (dyad q p))) at h3
  have hG:activeSlice C.tape.rotate (dyad q p)=G:=by rw [←he] <;>rfl
  rw [hG] at h3
  have hle:Module.finrank K (activeU C.tape.rotate G)≤G.card:=by
    unfold activeU
    have hh:=finrank_span_le_card (R:=K) (Set.range (fun j:{j // j∈G}=>C.tape.rotate.U j))
    rw [Set.toFinset_card] at hh
    exact hh.trans ((Fintype.card_range_le _).trans_eq (Fintype.card_coe G))
  have hsmall':G.card≤4:=hsmall
  have hGc:G.card=3∨G.card=4:=by omega
  rcases hGc with h3'|h4'
  · have hAtom:CAtom C.tape.rotate G:=⟨h3',q,p,hq,hp,hG⟩
    exact hc G hAtom j hj ((actA_res C hT ha ha1 j j).mpr rfl)
  · exact exact_noSupportFour hT.rotate (by decide) q p hq hp (hG.symm ▸ h4')

#print axioms actA_res
#print axioms actA_tri
#print axioms actA_bsolo
#print axioms actA_csolo
#print axioms actA_count
#print axioms selector_nonzero
#print axioms selector_rankone_small_forbidden
end M3Weighted233

/-! Canonical source body: Weighted233PairCapacity -/

/-! Any fixed missing coordinate supports at most two of the nine
weighted selectors. A third would yield a physical rank-nine
restriction on exactly nine labels, all in one literal plane,
contrary to sharp plane8. This proof works for arbitrary zero
patterns confined to that principal pair. -/
namespace M3Weighted233
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem selectors_independent (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0):LinearIndependent K C.selector:=by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  let f:Mat3 K→ₗ[K]K := (LinearMap.proj (resSlot j)).comp C.tape.alphaLin
  have hh:=congrArg f hg
  simp only [map_sum,map_smul,map_zero] at hh
  have hf:∀k,f (C.selector k)=if j=k then 1 else 0:=fun k=>selector_coeff C hT ha ha1 k j
  simp_rw [hf,smul_eq_mul] at hh
  simpa [mul_ite] using hh

theorem triKeep_card (P:Params K) (s:Fin 3):
    (Finset.univ.filter fun l:Fin 6=>P.triH l≠s∧P.triI l≠s).card=2:=by
  unfold Params.triH Params.triI
  fin_cases s <;>decide

theorem pair_selector_cap (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (s:Fin 3) (R:Finset (Fin 9))
    (hR:∀j∈R,C.uvec j s=0∧C.vvec j s=0):R.card≤2:=by
  classical
  by_contra! hbig
  obtain ⟨R0,hR0,hR03⟩:=Finset.exists_subset_card_eq (show 3≤R.card from by omega)
  let E:=Submodule.span K (Set.range fun j:{j // j∈R0}=>C.selector j)
  have hli:LinearIndependent K (fun j:{j // j∈R0}=>C.selector j.val):= (selectors_independent C hT ha ha1).comp (fun j:{j // j∈R0}=>j.val) Subtype.val_injective
  have hE3:Module.finrank K E=3:=by
    unfold E;rw [finrank_span_eq_card hli,Fintype.card_coe,hR03]
  let T0:Finset (Fin 6):=Finset.univ.filter (fun l=>C.P.triH l≠s∧C.P.triI l≠s)
  let B0:Finset (Fin 3):=Finset.univ.erase s
  let G:Finset Slots:=R0.image resSlot∪T0.image triSlot∪B0.image bSlot∪B0.image cSlot
  have hg9:G.card≤9:=by
    have hc0:=Finset.card_image_le (s:=R0) (f:=resSlot)
    have hc1:=Finset.card_image_le (s:=T0) (f:=triSlot)
    have hc2:=Finset.card_image_le (s:=B0) (f:=bSlot)
    have hc3:=Finset.card_image_le (s:=B0) (f:=cSlot)
    have hT0:T0.card=2:=triKeep_card C.P s
    have hB0:B0.card=2:=by simp [B0,Finset.card_erase_of_mem]
    have h1:=Finset.card_union_le (R0.image resSlot) (T0.image triSlot)
    have h2:=Finset.card_union_le (R0.image resSlot∪T0.image triSlot) (B0.image bSlot)
    have h3:=Finset.card_union_le (R0.image resSlot∪T0.image triSlot∪B0.image bSlot) (B0.image cSlot)
    change (R0.image resSlot∪T0.image triSlot∪B0.image bSlot∪B0.image cSlot).card≤9
    omega
  have hGsel:∀j∈R0,C.actA j⊆G:=by
    intro j hj l hl
    have ⟨hu,hv⟩:=hR j (hR0 hj)
    rcases l with l|l
    · have he:triSlot l∈C.actA j:=hl
      obtain ⟨h1,h2⟩:=(actA_tri C ha ha1 j l).mp he
      have ht:l∈T0:=by
        simp only [T0,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun hz=>h1 (hz ▸ hu),fun hz=>h2 (hz ▸ hv)⟩
      simp only [G,Finset.mem_union,Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨l,ht,rfl⟩))
    · rcases l with k|l
      · have hk:resSlot k∈C.actA j:=hl
        have hkj: k=j:=(actA_res C hT ha ha1 j k).mp hk
        subst k
        simp [G,Finset.mem_union,Finset.mem_image,resSlot,hj]
      · rcases l with k|k
        · have hk:bSlot k∈C.actA j:=hl
          have h1: C.uvec j k≠0:=(actA_bsolo C ha1 j k).mp hk |>.1
          have hk0:k∈B0:=by simp [B0,show k≠s from fun he=>h1 (he ▸ hu)]
          simp only [G,Finset.mem_union,Finset.mem_image]
          exact Or.inl (Or.inr ⟨k,hk0,rfl⟩)
        · have hk:cSlot k∈C.actA j:=hl
          have h1:C.vvec j k≠0:=(actA_csolo C ha1 j k).mp hk |>.1
          have hk0:k∈B0:=by simp [B0,show k≠s from fun he=>h1 (he ▸ hv)]
          simp only [G,Finset.mem_union,Finset.mem_image]
          exact Or.inr ⟨k,hk0,rfl⟩
  have hE:supported C.tape.rotate G E:=by
    intro A hA l hl
    let f:Mat3 K→ₗ[K]K :=(LinearMap.proj l).comp C.tape.alphaLin
    have hle:E≤f.ker:=by
      apply Submodule.span_le.mpr
      rintro M ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      change C.tape.alpha (C.selector j) l=0
      by_contra hn
      have hh:l∈C.actA j:=by simpa [Chart.actA,activeSlice,MatrixTape.alpha] using hn
      exact hl (hGsel j j.property hh)
    exact LinearMap.mem_ker.mp (hle hA)
  have h9:9≤G.card:=by simpa using native_three hT.rotate (by simp) (by simp) G E hE hE3
  have hG9:G.card=9:=by omega
  let p:Vec3 K:=Bmat.row s
  have hp:p≠0:=by
    fin_cases s
    · intro hz;have he:=congrFun hz (0:Fin 3);simp [p,Bmat,Matrix.row] at he
    · intro hz;have he:=congrFun hz (1:Fin 3);simp [p,Bmat,Matrix.row] at he
    · intro hz;have he:=congrFun hz (0:Fin 3);simp [p,Bmat,Matrix.row] at he
  have hpE:∀A∈E,leftApply p A=0:=by
    have hle:E≤(leftApply p (Q:=Fin 3)).ker:=by
      apply Submodule.span_le.mpr
      rintro M ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [leftApply_eq_vecMul]
      funext i
      have hh:((Bmat:Mat3 K)*C.selector j) s i=0:=by
        change ((Bmat:Mat3 K)*C.testOf (C.product j)) s i=0
        rw [M_testOf]
        change (1+C.P.a)*(Hmat C.P.a s i*(C.uvec j s*C.vvec j i))=0
        rw [(hR j (hR0 j.property)).1,zero_mul,mul_zero,mul_zero]
      simpa [p,Matrix.vecMul,dotProduct,Matrix.mul_apply,Matrix.row] using hh
    intro A hA
    exact LinearMap.mem_ker.mp (hle hA)
  have hpU:=native_nine_U_annihilator hT.rotate (by simp) (by simp) (by simp) G hG9 E hE hE3 p hpE
  let H:Submodule K (Vec3 K):=(dotLin p).ker
  have hH:Module.finrank K H=2:=by
    have he:=nonzeroForm_ker_finrank (dotLin p) (fun hz=>hp (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card] at he
    simp at he
    omega
  have hcap:=exact_plane_capacity8 hT.rotate (by decide)
  have h8:=hcap H hH G (fun i hi j=>by
    change dotProduct p (fun r=>C.tape.V i r j)=0
    have hh:leftApply p (C.tape.V i)=0:=hpU i hi
    simpa [leftApply_eq_vecMul,Matrix.vecMul] using congrFun hh j)
  omega

#print axioms selectors_independent
#print axioms pair_selector_cap
end M3Weighted233

/-! Canonical source body: Weighted233CommonPlane -/
/-! Two independent rank-one tests with a common physical row or column
must have union support at least eight. This exact old lemma removes
the matching-pair overlap cases without arbitrary span4. -/
namespace M3Weighted233
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem two_common_row_support8 {T:Tape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (a b r:Vec3 K) (hr:r≠0) (hli:LinearIndependent K (![a,b]:Fin 2→Vec3 K))
    (G:Finset I) (ha:∀i∉G,T.gamma (dyad a r) i=0)
    (hb:∀i∉G,T.gamma (dyad b r) i=0):8≤G.card:=by
  classical
  let H:=Submodule.span K (Set.range (![a,b]:Fin 2→Vec3 K))
  have hH:Module.finrank K H=2:=by
    unfold H;rw [finrank_span_eq_card hli,Fintype.card_fin]
  have hweak:WeakFullRowFourCapacity T:=by
    intro rr hrr E hE hdim L hL
    have hc:=exact_fullrow_four_capacity h hI rr hrr E hE hdim L hL
    omega
  apply common_row_plane_support_eight h (by simp) (exact_point_capacity3 h.reverse.rotate hI)
    hweak H hH r hr G
  intro v hv i hi
  let f:Vec3 K→ₗ[K]K:=(LinearMap.proj i).comp (T.gammaLin.comp (outerRightLin r))
  have hle:H≤f.ker:=by
    apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases j
    · exact ha i hi
    · exact hb i hi
  exact LinearMap.mem_ker.mp (hle hv)

theorem two_common_col_support8 {T:Tape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (q a b:Vec3 K) (hq:q≠0) (hli:LinearIndependent K (![a,b]:Fin 2→Vec3 K))
    (G:Finset I) (ha:∀i∉G,T.gamma (dyad q a) i=0)
    (hb:∀i∉G,T.gamma (dyad q b) i=0):8≤G.card:=by
  apply two_common_row_support8 h.reverse.rotate hI a b q hq hli G
  · intro i hi
    have he:=ha i hi
    have htr:(dyad q a).transpose=dyad a q:=by simp [dyad,Matrix.transpose_vecMulVec]
    rw [←htr,transpose_gamma];exact he
  · intro i hi
    have he:=hb i hi
    have htr:(dyad q b).transpose=dyad b q:=by simp [dyad,Matrix.transpose_vecMulVec]
    rw [←htr,transpose_gamma];exact he

#print axioms two_common_row_support8
#print axioms two_common_col_support8
end M3Weighted233

/-! Canonical source body: Weighted233DyadLin -/

namespace M3Weighted233
open M3Foundation M3Native M3Atoms M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def leftDyadLin (q:Vec3 K):Vec3 K→ₗ[K]Mat3 K where
  toFun p:=dyad q p
  map_add' p r:=by ext i j;simp [dyad,Matrix.vecMulVec_apply,mul_add]
  map_smul' c p:=by ext i j;simp [dyad,Matrix.vecMulVec_apply,mul_left_comm]

#print axioms leftDyadLin
end M3Weighted233

/-! Canonical source body: Weighted233MatchingUnion -/

/-! Common projective selector directions force a native two-test
row/column plane, hence union support eight. This single lemma
covers the old matching-pair restrictions and the two missing-zero
pairs of the exceptional branch. -/
namespace M3Weighted233
open M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]


theorem same_col_selector_union8 (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (hne:j≠k)
    (q p r:Vec3 K) (hq:q≠0) (hj:C.selector j=dyad q p) (hk:C.selector k=dyad q r):
    8≤(C.actA j∪C.actA k).card:=by
  classical
  have hinj:Function.Injective (![j,k]:Fin 2→Fin 9):=by
    intro x y he;fin_cases x <;>fin_cases y <;>simp [hne,hne.symm] at *
  have hli:= (selectors_independent C hT ha ha1).comp (![j,k]:Fin 2→Fin 9) hinj
  have hp:LinearIndependent K (![p,r]:Fin 2→Vec3 K):=by
    apply LinearIndependent.of_comp (leftDyadLin q)
    have he:C.selector ∘ (![j,k]:Fin 2→Fin 9)=leftDyadLin q ∘ (![p,r]:Fin 2→Vec3 K):=by
      funext i;fin_cases i
      · exact hj
      · exact hk
    rwa [he] at hli
  apply two_common_col_support8 hT.rotate (by decide) q p r hq hp
  · intro l hl
    have hh:l∉C.actA j:=fun hm=>hl (Finset.mem_union.mpr (Or.inl hm))
    simpa [Chart.actA,activeSlice,hj] using hh
  · intro l hl
    have hh:l∉C.actA k:=fun hm=>hl (Finset.mem_union.mpr (Or.inr hm))
    simpa [Chart.actA,activeSlice,hk] using hh

theorem same_row_selector_union8 (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (hne:j≠k)
    (p q r:Vec3 K) (hp:p≠0) (hj:C.selector j=dyad q p) (hk:C.selector k=dyad r p):
    8≤(C.actA j∪C.actA k).card:=by
  classical
  have hinj:Function.Injective (![j,k]:Fin 2→Fin 9):=by
    intro x y he;fin_cases x <;>fin_cases y <;>simp [hne,hne.symm] at *
  have hli:= (selectors_independent C hT ha ha1).comp (![j,k]:Fin 2→Fin 9) hinj
  have hq:LinearIndependent K (![q,r]:Fin 2→Vec3 K):=by
    apply LinearIndependent.of_comp (outerRightLin p)
    have he:C.selector ∘ (![j,k]:Fin 2→Fin 9)=outerRightLin p ∘ (![q,r]:Fin 2→Vec3 K):=by
      funext i;fin_cases i
      · exact hj
      · exact hk
    rwa [he] at hli
  apply two_common_row_support8 hT.rotate (by decide) q r p hp hq
  · intro l hl
    have hh:l∉C.actA j:=fun hm=>hl (Finset.mem_union.mpr (Or.inl hm))
    simpa [Chart.actA,activeSlice,hj] using hh
  · intro l hl
    have hh:l∉C.actA k:=fun hm=>hl (Finset.mem_union.mpr (Or.inr hm))
    simpa [Chart.actA,activeSlice,hk] using hh

theorem other_exhaust (s i:Fin 3) (h1:i≠firstOther s) (h2:i≠secondOther s):i=s:=by
  by_contra hn
  exact (other_cases s i hn).elim h1 h2

theorem matching_projectiveU_union8 (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (hne:j≠k)
    (s:Fin 3) (hj:C.matching j s) (hk:C.matching k s)
    (c:K) (hup:C.uvec j=c • C.uvec k):
    8≤(C.actA j∪C.actA k).card:=by
  let f:=firstOther s
  let g:=secondOther s
  let q (l:Fin 9):Vec3 K:=Binv.mulVec (fun r=>Hmat C.P.a r f*C.uvec l r)
  let p (l:Fin 9):Vec3 K:=fun t=>(1+C.P.a)*(Hmat C.P.a f f)⁻¹*Hmat C.P.a f t*C.vvec l t
  have he1:C.selector j=dyad (q j) (p j):=
    testOf_principal_pair C ha (C.uvec j) (C.vvec j) f g
      (fun r h1 h2=>by rw [other_exhaust s r h1 h2];exact hj.1.1)
      (fun r h1 h2=>by rw [other_exhaust s r h1 h2];exact hj.2.1)
  have he2:C.selector k=dyad (q k) (p k):=
    testOf_principal_pair C ha (C.uvec k) (C.vvec k) f g
      (fun r h1 h2=>by rw [other_exhaust s r h1 h2];exact hk.1.1)
      (fun r h1 h2=>by rw [other_exhaust s r h1 h2];exact hk.2.1)
  have hq:q j=c • q k:=by
    unfold q
    have he:(fun r=>Hmat C.P.a r f*C.uvec j r)=c • (fun r=>Hmat C.P.a r f*C.uvec k r):=by
      funext r
      rw [hup]
      simp [smul_eq_mul,mul_left_comm]
    rw [he,Matrix.mulVec_smul]
  have hq0:q k≠0:=by
    intro hz;apply selector_nonzero C hT ha ha1 k;rw [he2,hz];simp [dyad]
  have he1':C.selector j=dyad (q k) (c • p j):=by
    rw [he1,hq]
    ext i l
    simp [dyad,Matrix.vecMulVec_apply] <;>ring
  exact same_col_selector_union8 C hT ha ha1 j k hne _ _ _ hq0 he1' he2

theorem matching_projectiveV_union8 (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (hne:j≠k)
    (s:Fin 3) (hj:C.matching j s) (hk:C.matching k s)
    (c:K) (hvp:C.vvec j=c • C.vvec k):
    8≤(C.actA j∪C.actA k).card:=by
  let f:=firstOther s
  let g:=secondOther s
  let q (l:Fin 9):Vec3 K:=Binv.mulVec (fun r=>Hmat C.P.a r f*C.uvec l r)
  let p (l:Fin 9):Vec3 K:=fun t=>(1+C.P.a)*(Hmat C.P.a f f)⁻¹*Hmat C.P.a f t*C.vvec l t
  have he1:C.selector j=dyad (q j) (p j):=
    testOf_principal_pair C ha (C.uvec j) (C.vvec j) f g
      (fun r h1 h2=>by rw [other_exhaust s r h1 h2];exact hj.1.1)
      (fun r h1 h2=>by rw [other_exhaust s r h1 h2];exact hj.2.1)
  have he2:C.selector k=dyad (q k) (p k):=
    testOf_principal_pair C ha (C.uvec k) (C.vvec k) f g
      (fun r h1 h2=>by rw [other_exhaust s r h1 h2];exact hk.1.1)
      (fun r h1 h2=>by rw [other_exhaust s r h1 h2];exact hk.2.1)
  have hp:p j=c • p k:=by
    unfold p
    funext r
    rw [hvp]
    simp [smul_eq_mul] <;>ring
  have hp0:p k≠0:=by
    intro hz;apply selector_nonzero C hT ha ha1 k;rw [he2,hz];simp [dyad]
  have he1':C.selector j=dyad (c • q j) (p k):=by
    rw [he1,hp]
    ext i l;simp [dyad,Matrix.vecMulVec_apply] <;>ring
  exact same_row_selector_union8 C hT ha ha1 j k hne _ _ _ hp0 he1' he2

#print axioms same_col_selector_union8
#print axioms same_row_selector_union8
#print axioms matching_projectiveU_union8
#print axioms matching_projectiveV_union8
end M3Weighted233

/-! Canonical source body: Weighted233PairLine -/

/-! Any nonzero incoming form on a fixed principal pair cuts one
projective direction. The twelve exact coefficient pairs are
verified in the generic-a field chart. -/
namespace M3Weighted233
open scoped Matrix
variable {K:Type*} [Field K]

def fPair (P:Params K) :Fin 3→Fin 3→K×K:=
  ![![(0,0),(1,P.d),(P.e,1)],![(-P.a,-P.a),(0,0),(1,1)],
    ![(-P.a,1),(-P.a,1),(0,0)]]
def gPair (P:Params K) :Fin 3→Fin 3→K×K:=
  ![![(0,0),(1,P.b),(P.c,1)],![(P.a,1),(0,0),(P.a,1)],
    ![(P.a,-P.a),(-1,1),(0,0)]]

theorem fPair_formula (P:Params K) (ha:P.a≠0) (s i:Fin 3) (hne:i≠s)
    (u:Vec3 K) (hu:u s=0):
    P.a*P.f u i=(fPair P s i).1*u (firstOther s)+(fPair P s i).2*u (secondOther s):=by
  fin_cases s <;>fin_cases i <;>simp [Params.f,fPair,firstOther,secondOther,hu] at * <;>
    field_simp [ha] <;>ring

theorem gPair_formula (P:Params K) (ha:P.a≠0) (s i:Fin 3) (hne:i≠s)
    (u:Vec3 K) (hu:u s=0):
    P.a*P.g u i=(gPair P s i).1*u (firstOther s)+(gPair P s i).2*u (secondOther s):=by
  fin_cases s <;>fin_cases i <;>simp [Params.g,gPair,firstOther,secondOther,hu] at * <;>
    field_simp [ha] <;>ring

theorem fPair_nonzero (P:Params K) (ha:P.a≠0) (s i:Fin 3) (hne:i≠s):
    (fPair P s i).1≠0∨(fPair P s i).2≠0:=by
  fin_cases s <;>fin_cases i <;>simp [fPair,ha] at *

theorem gPair_nonzero (P:Params K) (ha:P.a≠0) (s i:Fin 3) (hne:i≠s):
    (gPair P s i).1≠0∨(gPair P s i).2≠0:=by
  fin_cases s <;>fin_cases i <;>simp [gPair,ha] at *

theorem pair_relation_projective (u v:Vec3 K) (s:Fin 3) (hu:missingVec u s) (hv:missingVec v s)
    (A B:K) (hAB:A≠0∨B≠0)
    (h1:A*u (firstOther s)+B*u (secondOther s)=0)
    (h2:A*v (firstOther s)+B*v (secondOther s)=0):
    ∃c:K,c≠0∧u=c • v:=by
  let f:=firstOther s
  let g:=secondOther s
  have huf:u f≠0:=hu.2 _ (firstOther_ne s)
  have hug:u g≠0:=hu.2 _ (secondOther_ne s)
  have hvf:v f≠0:=hv.2 _ (firstOther_ne s)
  have hvg:v g≠0:=hv.2 _ (secondOther_ne s)
  change A*u f+B*u g=0 at h1
  change A*v f+B*v g=0 at h2
  have hcross:u f*v g=v f*u g:=by
    rcases hAB with hA|hB
    · apply mul_left_cancel₀ hA
      linear_combination v g*h1-u g*h2
    · apply mul_left_cancel₀ hB
      linear_combination u f*h2-v f*h1
  let c:=u f/v f
  refine ⟨c,div_ne_zero huf hvf,?_⟩
  funext i
  change u i=c*v i
  by_cases hi:i=s
  · rw [hi,hu.1,hv.1,mul_zero]
  · rcases other_cases s i hi with he|he
    · change i=f at he
      rw [he];dsimp [c];field_simp [hvf]
    · change i=g at he
      rw [he];dsimp [c]
      apply mul_left_cancel₀ hvf
      calc
        _=u f*v g:=hcross.symm
        _=_:=by field_simp [hvf]

theorem f_pair_projective (P:Params K) (ha:P.a≠0) (s i:Fin 3) (hne:i≠s)
    (u v:Vec3 K) (hu:missingVec u s) (hv:missingVec v s) (hu0:P.f u i=0) (hv0:P.f v i=0):
    ∃c:K,c≠0∧u=c • v:=by
  have he1:=fPair_formula P ha s i hne u hu.1
  have he2:=fPair_formula P ha s i hne v hv.1
  rw [hu0,mul_zero] at he1
  rw [hv0,mul_zero] at he2
  exact pair_relation_projective u v s hu hv _ _ (fPair_nonzero P ha s i hne) he1.symm he2.symm

theorem g_pair_projective (P:Params K) (ha:P.a≠0) (s i:Fin 3) (hne:i≠s)
    (u v:Vec3 K) (hu:missingVec u s) (hv:missingVec v s) (hu0:P.g u i=0) (hv0:P.g v i=0):
    ∃c:K,c≠0∧u=c • v:=by
  have he1:=gPair_formula P ha s i hne u hu.1
  have he2:=gPair_formula P ha s i hne v hv.1
  rw [hu0,mul_zero] at he1
  rw [hv0,mul_zero] at he2
  exact pair_relation_projective u v s hu hv _ _ (gPair_nonzero P ha s i hne) he1.symm he2.symm

#print axioms fPair_formula
#print axioms gPair_formula
#print axioms pair_relation_projective
#print axioms f_pair_projective
#print axioms g_pair_projective
end M3Weighted233

/-! Canonical source body: Weighted233Incoming -/

/-! Any class containing two matching selectors has an empty incoming
column in both lift matrices. Uniform proof: the offending incoming
coefficient forces one projective direction and removes one solo,
giving at most seven native support labels, against the exact
common-row/column support-eight bound. -/
namespace M3Weighted233
open M3Foundation
variable {K:Type*} [Field K] [IsAlgClosed K]

def slotCover (R:Finset (Fin 9)) (T:Finset (Fin 6)) (B C:Finset (Fin 3)):Finset Slots :=
  R.image resSlot∪T.image triSlot∪B.image bSlot∪C.image cSlot

theorem slotCover_card (R:Finset (Fin 9)) (T:Finset (Fin 6)) (B C:Finset (Fin 3)):
    (slotCover R T B C).card≤R.card+T.card+B.card+C.card:=by
  have hc0:=Finset.card_image_le (s:=R) (f:=resSlot)
  have hc1:=Finset.card_image_le (s:=T) (f:=triSlot)
  have hc2:=Finset.card_image_le (s:=B) (f:=bSlot)
  have hc3:=Finset.card_image_le (s:=C) (f:=cSlot)
  have h1:=Finset.card_union_le (R.image resSlot) (T.image triSlot)
  have h2:=Finset.card_union_le (R.image resSlot∪T.image triSlot) (B.image bSlot)
  have h3:=Finset.card_union_le (R.image resSlot∪T.image triSlot∪B.image bSlot) (C.image cSlot)
  unfold slotCover
  omega

theorem actA_subset_cover (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9)
    (R:Finset (Fin 9)) (T:Finset (Fin 6)) (B D:Finset (Fin 3))
    (hR:j∈R)
    (hTi:∀l,C.uvec j (C.P.triH l)≠0→C.vvec j (C.P.triI l)≠0→l∈T)
    (hBi:∀l,C.uvec j l≠0→C.P.g (C.vvec j) l≠0→l∈B)
    (hDi:∀l,C.vvec j l≠0→C.P.f (C.uvec j) l≠0→l∈D):
    C.actA j⊆slotCover R T B D:=by
  classical
  intro l hl
  rcases l with l|l
  · have hh:triSlot l∈C.actA j:=hl
    obtain ⟨h1,h2⟩:=(actA_tri C ha ha1 j l).mp hh
    simp only [slotCover,Finset.mem_union,Finset.mem_image]
    exact Or.inl (Or.inl (Or.inr ⟨l,hTi l h1 h2,rfl⟩))
  · rcases l with k|l
    · have hh:resSlot k∈C.actA j:=hl
      have hk:k=j:=(actA_res C hT ha ha1 j k).mp hh
      subst k
      simp only [slotCover,Finset.mem_union,Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl ⟨j,hR,rfl⟩))
    · rcases l with k|k
      · have hh:bSlot k∈C.actA j:=hl
        obtain ⟨h1,h2⟩:=(actA_bsolo C ha1 j k).mp hh
        simp only [slotCover,Finset.mem_union,Finset.mem_image]
        exact Or.inl (Or.inr ⟨k,hBi k h1 h2,rfl⟩)
      · have hh:cSlot k∈C.actA j:=hl
        obtain ⟨h1,h2⟩:=(actA_csolo C ha1 j k).mp hh
        simp only [slotCover,Finset.mem_union,Finset.mem_image]
        exact Or.inr ⟨k,hDi k h1 h2,rfl⟩

theorem matching_union_Cmiss7 (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (hne:j≠k)
    (s i:Fin 3) (his:i≠s) (hj:C.matching j s) (hk:C.matching k s)
    (hjf:C.P.f (C.uvec j) i=0) (hkf:C.P.f (C.uvec k) i=0):
    (C.actA j∪C.actA k).card≤7:=by
  classical
  let R:Finset (Fin 9):={j,k}
  let T:Finset (Fin 6):=Finset.univ.filter (fun l=>C.P.triH l≠s∧C.P.triI l≠s)
  let B:Finset (Fin 3):=Finset.univ.erase s
  let D:Finset (Fin 3):=B.erase i
  have hR:R.card=2:=by simp [R,hne]
  have hT':T.card=2:=triKeep_card C.P s
  have hB:B.card=2:=by simp [B,Finset.card_erase_of_mem]
  have hD:D.card=1:=by rw [show D=B.erase i from rfl,Finset.card_erase_of_mem (by simp [B,his]),hB]
  have hcov:∀l∈R,l=j∨l=k:=by intro l hl;simpa [R] using hl
  have hsub:∀l∈R,C.actA l⊆slotCover R T B D:=by
    intro l hl
    have hm:C.matching l s:=(hcov l hl).elim (fun h=>h.symm ▸ hj) (fun h=>h.symm ▸ hk)
    have hf:C.P.f (C.uvec l) i=0:=(hcov l hl).elim (fun h=>h.symm ▸ hjf) (fun h=>h.symm ▸ hkf)
    apply actA_subset_cover C hT ha ha1 l R T B D hl
    · intro t hu hv
      simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun hz=>hu (hz.symm ▸ hm.1.1),fun hz=>hv (hz.symm ▸ hm.2.1)⟩
    · intro t hu hg
      exact Finset.mem_erase.mpr ⟨fun hz=>hu (hz.symm ▸ hm.1.1),Finset.mem_univ _⟩
    · intro t hv hg
      exact Finset.mem_erase.mpr ⟨fun hz=>hg (hz.symm ▸ hf),
        Finset.mem_erase.mpr ⟨fun hz=>hv (hz.symm ▸ hm.2.1),Finset.mem_univ _⟩⟩
  have hle:=Finset.card_le_card (Finset.union_subset (hsub j (by simp [R])) (hsub k (by simp [R])))
  have hc:=slotCover_card R T B D
  omega

theorem matching_union_Bmiss7 (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (hne:j≠k)
    (s i:Fin 3) (his:i≠s) (hj:C.matching j s) (hk:C.matching k s)
    (hjg:C.P.g (C.vvec j) i=0) (hkg:C.P.g (C.vvec k) i=0):
    (C.actA j∪C.actA k).card≤7:=by
  classical
  let R:Finset (Fin 9):={j,k}
  let T:Finset (Fin 6):=Finset.univ.filter (fun l=>C.P.triH l≠s∧C.P.triI l≠s)
  let D:Finset (Fin 3):=Finset.univ.erase s
  let B:Finset (Fin 3):=D.erase i
  have hR:R.card=2:=by simp [R,hne]
  have hT':T.card=2:=triKeep_card C.P s
  have hD:D.card=2:=by simp [D,Finset.card_erase_of_mem]
  have hB:B.card=1:=by rw [show B=D.erase i from rfl,Finset.card_erase_of_mem (by simp [D,his]),hD]
  have hcov:∀l∈R,l=j∨l=k:=by intro l hl;simpa [R] using hl
  have hsub:∀l∈R,C.actA l⊆slotCover R T B D:=by
    intro l hl
    have hm:C.matching l s:=(hcov l hl).elim (fun h=>h.symm ▸ hj) (fun h=>h.symm ▸ hk)
    have hg:C.P.g (C.vvec l) i=0:=(hcov l hl).elim (fun h=>h.symm ▸ hjg) (fun h=>h.symm ▸ hkg)
    apply actA_subset_cover C hT ha ha1 l R T B D hl
    · intro t hu hv
      simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun hz=>hu (hz.symm ▸ hm.1.1),fun hz=>hv (hz.symm ▸ hm.2.1)⟩
    · intro t hu hf
      exact Finset.mem_erase.mpr ⟨fun hz=>hf (hz.symm ▸ hg),
        Finset.mem_erase.mpr ⟨fun hz=>hu (hz.symm ▸ hm.1.1),Finset.mem_univ _⟩⟩
    · intro t hv hf
      exact Finset.mem_erase.mpr ⟨fun hz=>hv (hz.symm ▸ hm.2.1),Finset.mem_univ _⟩
  have hle:=Finset.card_le_card (Finset.union_subset (hsub j (by simp [R])) (hsub k (by simp [R])))
  have hc:=slotCover_card R T B D
  omega

theorem matching_double_empty (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) (hne:j≠k)
    (s:Fin 3) (hj:C.matching j s) (hk:C.matching k s):
    (∀i,i≠s→C.Kmat i s=0)∧(∀i,i≠s→C.Kmirror i s=0):=by
  constructor
  · intro i hi
    by_contra hn
    have hf:=missing_primary_incoming C hT ha ha1 j i s hi hj.2.1 (hj.2.2 i hi) hn
    have hf':=missing_primary_incoming C hT ha ha1 k i s hi hk.2.1 (hk.2.2 i hi) hn
    obtain ⟨c,hc,he⟩:=f_pair_projective C.P ha s i hi _ _ hj.1 hk.1 hf hf'
    have h8:=matching_projectiveU_union8 C hT ha ha1 j k hne s hj hk c he
    have h7:=matching_union_Cmiss7 C hT ha ha1 j k hne s i hi hj hk hf hf'
    omega
  · intro i hi
    by_contra hn
    have hg:=missing_mirror_incoming C hT ha ha1 j i s hi hj.1.1 (hj.1.2 i hi) hn
    have hg':=missing_mirror_incoming C hT ha ha1 k i s hi hk.1.1 (hk.1.2 i hi) hn
    obtain ⟨c,hc,he⟩:=g_pair_projective C.P ha s i hi _ _ hj.2 hk.2 hg hg'
    have h8:=matching_projectiveV_union8 C hT ha ha1 j k hne s hj hk c he
    have h7:=matching_union_Bmiss7 C hT ha ha1 j k hne s i hi hj hk hg hg'
    omega

#print axioms matching_union_Cmiss7
#print axioms matching_union_Bmiss7
#print axioms matching_double_empty
end M3Weighted233
