import OddColoopRankPack
import OddOldEmptyBasePack

/-! Exact source body: OddOldEmptyExactU.lean -/

/-! Uniform exact rank of the nonempty residual U bank. The old
product's one-dimensional kernel is supported on the nonempty
coordinates; the entire two-dimensional unknown kernel cannot be
supported there, by the already proved oldempty non-coloop guard. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def nonemptyTag666 (T:Tape) (i:OddN):K:=if i.val∈oldEmpty666 T then 0 else 1

theorem nonemptyTag_exact666 (T:Tape):
    groupLabels oddUnknown666 (nonemptyTag666 T) 1=oldNonempty666 T:=by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨j,rfl,hj⟩:=(mem_groupLabels oddUnknown666 (nonemptyTag666 T) 1 i).mp hi
    exact Finset.mem_sdiff.mpr ⟨j.property,fun he=>by simp [nonemptyTag666,he] at hj⟩
  · intro hi
    let j:OddN:=⟨i,(Finset.mem_sdiff.mp hi).1⟩
    exact (mem_groupLabels oddUnknown666 (nonemptyTag666 T) 1 i).mpr
      ⟨j,rfl,by simp [nonemptyTag666,j,(Finset.mem_sdiff.mp hi).2]⟩

theorem old_product_supported_nonempty666 (T:Tape):
    directedOldProduct666 T≤fibreSupported (nonemptyTag666 T) 1:=by
  classical
  intro v hv i hi
  have he:i.val∈oldEmpty666 T:=by
    by_contra hn
    simp [nonemptyTag666,hn] at hi
  have hβ(j:Fin 2):unknownBeta666 T j i=0:=by
    fin_cases j
    · exact (Finset.mem_filter.mp he).2.1
    · exact (Finset.mem_filter.mp he).2.2
  obtain ⟨u,hu,w,hw,rfl⟩:=Submodule.mem_sup.mp hv
  obtain ⟨u',hu',rfl⟩:=Submodule.mem_map.mp hu
  obtain ⟨w',hw',rfl⟩:=Submodule.mem_map.mp hw
  change unknownBeta666 T 0 i*u' i+unknownBeta666 T 1 i*w' i=0
  rw [hβ 0,hβ 1,zero_mul,zero_mul,add_zero]

set_option maxHeartbeats 800000 in
theorem old_nonempty_U_relation_rank666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (he:(oldEmpty666 R.T).Nonempty) (h3:Module.finrank K (directedOldProduct666 R.T)=3):
    Module.finrank K ↥((unknownUMap666 R.T).ker⊓fibreSupported (nonemptyTag666 R.T) 1)=1:=by
  classical
  let T:=R.T
  let P:=directedOldProduct666 T
  let f:=unknownUMap666 T
  let H:=fibreSupported (nonemptyTag666 T) 1
  let L:=f.ker⊓H
  let g:=f.domRestrict P
  have hr:g.range=P.map f:=by
    ext v
    constructor
    · rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩;exact ⟨⟨x,hx⟩,rfl⟩
  have hsum:=LinearMap.finrank_range_add_finrank_ker g
  rw [hr,directed_old_product_image_rank666 R D,h3] at hsum
  let B:=g.ker.map P.subtype
  have hsub:B≤L:=by
    rintro v ⟨x,hx,rfl⟩
    exact ⟨hx,old_product_supported_nonempty666 T x.property⟩
  have hBd:Module.finrank K B=1:=by
    rw [←(Submodule.equivMapOfInjective P.subtype Subtype.val_injective g.ker).finrank_eq]
    omega
  have hlo:=Submodule.finrank_mono hsub
  have hlt:L<f.ker:=by
    apply lt_of_le_of_ne inf_le_left
    intro hEq
    obtain ⟨i,hi⟩:=he
    let j:OddN:=⟨i,(Finset.mem_filter.mp hi).1⟩
    have hz:unknownUColoop666 T j:=by
      intro v hv
      have hh:v∈f.ker⊓H:=by rw [hEq];exact hv
      have hn:j.val∈oldEmpty666 T:=hi
      exact hh.2 j (by simp [nonemptyTag666,hn])
    exact old_empty_no_U_coloop666 R D j hi hz
  have hup:=Submodule.finrank_lt_finrank_of_lt hlt
  change Module.finrank K L<Module.finrank K (unknownUMap666 T).ker at hup
  rw [unknown_U_relrank666 R D] at hup
  change Module.finrank K L=1
  omega

set_option maxHeartbeats 800000 in
theorem old_nonempty_U_rank666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (he:(oldEmpty666 R.T).Nonempty) (h3:Module.finrank K (directedOldProduct666 R.T)=3):
    Module.finrank K (activeU R.T (oldNonempty666 R.T))+(oldEmpty666 R.T).card=8:=by
  classical
  let T:=R.T
  let f:=unknownUMap666 T
  let H:=fibreSupported (nonemptyTag666 T) 1
  let g:=f.domRestrict H
  have hr:g.range=activeU T (oldNonempty666 T):=by
    have hmap:g.range=H.map f:=by
      ext v
      constructor
      · rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,rfl⟩
      · rintro ⟨x,hx,rfl⟩;exact ⟨⟨x,hx⟩,rfl⟩
    rw [hmap]
    change (fibreSupported (nonemptyTag666 T) 1).map (bankMap (fun i:OddN=>T.U i))=_
    rw [fibre_U_image,nonemptyTag_exact666]
  have hk:g.ker.map H.subtype=f.ker⊓H:=by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩;exact ⟨hx,x.property⟩
    · rintro ⟨hf,hH⟩
      exact ⟨⟨v,hH⟩,hf,rfl⟩
  have hkd:= (Submodule.equivMapOfInjective H.subtype Subtype.val_injective g.ker).finrank_eq
  rw [hk,old_nonempty_U_relation_rank666 R D he h3] at hkd
  have hHd:Module.finrank K H=(oldNonempty666 T).card:=by
    rw [show H=fibreSupported (nonemptyTag666 T) 1 from rfl,fibreSupported_finrank,←groupLabels_card,nonemptyTag_exact666]
  have hsum:=LinearMap.finrank_range_add_finrank_ker g
  rw [hr,hkd,hHd] at hsum
  have hc:=old_nonempty_card666 T
  change Module.finrank K (activeU T (oldNonempty666 T))+(oldEmpty666 T).card=8
  omega

theorem old_Csolo_U_nonempty_bank666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (j:Fin 2):
    R.T.U (oddCsolo666 (flipOld666 j))∈activeU R.T (oldNonempty666 R.T):=by
  let T:=R.T
  have hsub:directedProduct666 T j≤directedOldProduct666 T:=by fin_cases j <;> first | exact le_sup_left | exact le_sup_right
  have he:(directedProduct666 T j).map (unknownUMap666 T)≤
      (fibreSupported (nonemptyTag666 T) 1).map (unknownUMap666 T):=
    Submodule.map_mono (hsub.trans (old_product_supported_nonempty666 T))
  rw [directed_product_image666 R D j] at he
  change K∙T.U (oddCsolo666 (flipOld666 j))≤(fibreSupported (nonemptyTag666 T) 1).map (bankMap (fun i:OddN=>T.U i)) at he
  rw [fibre_U_image,nonemptyTag_exact666] at he
  exact he (Submodule.mem_span_singleton_self _)

theorem old_residual_U_eq666 (R:NormalOdd666 K) (D:OddSixAxes666 R):
    activeU R.T (oldResidual666 R.T)=activeU R.T (oldNonempty666 R.T):=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases Finset.mem_union.mp i.property with hN|hC
    · exact activeU_mem R.T _ i hN
    · rcases Finset.mem_insert.mp hC with h0|h1
      · have hh:=old_Csolo_U_nonempty_bank666 R D 1
        change R.T.U i.val∈activeU R.T (oldNonempty666 R.T)
        rw [h0]
        exact hh
      · have hh:=old_Csolo_U_nonempty_bank666 R D 0
        change R.T.U i.val∈activeU R.T (oldNonempty666 R.T)
        rw [Finset.mem_singleton.mp h1]
        exact hh
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact activeU_mem R.T _ i (Finset.mem_union_left _ i.property)

#print axioms old_nonempty_U_relation_rank666
#print axioms old_nonempty_U_rank666
#print axioms old_residual_U_eq666
end M3Odd222


/-! Exact source body: OddOldEmptyInvariant.lean -/

/-! In central Gamma rank three with at least one old-empty label,
the three-dimensional old-word product is exactly a generically
weighted Gamma code. The resulting ratio preserves the code, and
the two original multipliers are diagonal on its literal fibres.
Old-empty coordinates are assigned a separate fresh tag. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

structure OldEmptyInvariant666 (T:Tape) where
  c : K
  cNZ : c≠0
  u : OddN→K
  uEq : ∀i,u i=unknownBeta666 T 0 i+c*unknownBeta666 T 1 i
  uZero : ∀i,u i=0↔i.val∈oldEmpty666 T
  fresh : K
  freshAvoid : ∀i,unknownBeta666 T 1 i/u i≠fresh
  τ : OddN→K
  τEq : τ=markOld oddUnknown666 (oldEmpty666 T) (fun i=>unknownBeta666 T 1 i/u i) fresh
  weightEq : (unknownGamma666 T).range.map (M3CriticalFive.diagMul u)=directedOldProduct666 T
  firstMultiplier : ∀v∈directedOldProduct666 T,(fun i=>1-c*τ i)*v∈directedProduct666 T 0
  secondMultiplier : ∀v∈directedOldProduct666 T,τ*v∈directedProduct666 T 1

set_option maxHeartbeats 1300000 in
theorem old_product_invariant666 (R:NormalOdd666 K)
    (h3:Module.finrank K (oldGammaSpan666 R.T)=3)
    (hP3:Module.finrank K (directedOldProduct666 R.T)=3):
    Nonempty (OldEmptyInvariant666 R.T):=by
  classical
  let T:=R.T
  let b₀:=unknownBeta666 T 0
  let b₁:=unknownBeta666 T 1
  let P:=directedOldProduct666 T
  change Module.finrank K P=3 at hP3
  let A:=directedProduct666 T 0
  let B:=directedProduct666 T 1
  obtain ⟨c,hc⟩:=exists_fresh_fibre (fun i:Option OddN=>match i with | none=>0 | some j=>-b₀ j/b₁ j)
  have hc0:c≠0:=(hc none).symm
  let u:OddN→K:=fun i=>b₀ i+c*b₁ i
  have hu(i:OddN):u i=0↔i.val∈oldEmpty666 T:=by
    constructor
    · intro hz
      have hb:b₁ i=0:=by
        by_contra hb
        have hbad:c=-b₀ i/b₁ i:=by
          apply (eq_div_iff hb).mpr
          change b₀ i+c*b₁ i=0 at hz
          linear_combination hz
        exact (hc (some i)) hbad.symm
      have hb0:b₀ i=0:=by simpa [u,hb] using hz
      exact Finset.mem_filter.mpr ⟨i.property,hb0,hb⟩
    · intro he
      have hh: b₀ i=0∧b₁ i=0:=(Finset.mem_filter.mp he).2
      simp [u,hh.1,hh.2]
  let S:Submodule K (OddN→K):=(unknownGamma666 T).range.map (M3CriticalFive.diagMul u)
  have hSP:S≤P:=by
    rintro z ⟨v,⟨a,rfl⟩,rfl⟩
    let w:=unknownGamma666 T a
    have hu0:b₀*w∈A:=⟨w,⟨a,rfl⟩,rfl⟩
    have hu1:b₁*w∈B:=⟨w,⟨a,rfl⟩,rfl⟩
    have he:M3CriticalFive.diagMul u w=b₀*w+c•(b₁*w):=by funext i;change (b₀ i+c*b₁ i)*w i=b₀ i*w i+c*(b₁ i*w i);ring
    change M3CriticalFive.diagMul u w∈A⊔B
    rw [he]
    exact Submodule.add_mem _ ((show A≤A⊔B from le_sup_left) hu0) ((show B≤A⊔B from le_sup_right) (Submodule.smul_mem _ c hu1))
  let r:OddN→V:=fun i=>wRow T (basisE 2) i.val
  let H:=Submodule.span K (Set.range fun i:OddN=>u i•r i)
  have hH:H=oldGammaSpan666 T:=by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change u i•r i∈oldGammaSpan666 T
      by_cases hE:i.val∈oldEmpty666 T
      · rw [(hu i).mpr hE,zero_smul];exact Submodule.zero_mem _
      · have hi:i.val∈oldNonempty666 T:=Finset.mem_sdiff.mpr ⟨i.property,hE⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val,hi⟩,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      let j:OddN:=⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩
      have hn:u j≠0:=fun he=>(Finset.mem_sdiff.mp i.property).2 ((hu j).mp he)
      exact (Submodule.smul_mem_iff _ hn).mp (Submodule.subset_span ⟨j,rfl⟩)
  have hS3:Module.finrank K S=3:=by
    change Module.finrank K ((rowCodeLin666 r).range.map (M3CriticalFive.diagMul u))=3
    rw [weightedRowCode_range666,rowCode_rank666]
    change Module.finrank K H=3
    rw [hH,h3]
  have hSPeq:S=P:=Submodule.eq_of_le_of_finrank_le hSP (by omega)
  obtain ⟨fresh,hfresh⟩:=exists_fresh_fibre (fun i:OddN=>b₁ i/u i)
  let τ:=markOld oddUnknown666 (oldEmpty666 T) (fun i=>b₁ i/u i) fresh
  have hmult₀(v:OddN→K) (hv:v∈P):(fun i=>1-c*τ i)*v∈A:=by
    rw [←hSPeq] at hv
    obtain ⟨w,⟨a,rfl⟩,rfl⟩:=Submodule.mem_map.mp hv
    let w:=unknownGamma666 T a
    have he:(fun i=>1-c*τ i)*(M3CriticalFive.diagMul u w)=b₀*w:=by
      funext i
      by_cases hE:i.val∈oldEmpty666 T
      · have hz:u i=0:=(hu i).mpr hE
        have hb:b₀ i=0:=(Finset.mem_filter.mp hE).2.1
        change (1-c*τ i)*(u i*w i)=b₀ i*w i
        simp [hz,hb]
      · have hn:u i≠0:=fun hz=>hE ((hu i).mp hz)
        change (1-c*τ i)*(u i*w i)=b₀ i*w i
        have hτ:τ i=b₁ i/u i:=by simp [τ,markOld,hE]
        rw [hτ]
        field_simp [hn]
        simp [u] <;> ring
    change (fun i=>1-c*τ i)*(M3CriticalFive.diagMul u w)∈A
    rw [he]
    exact ⟨w,⟨a,rfl⟩,rfl⟩
  have hmult₁(v:OddN→K) (hv:v∈P):τ*v∈B:=by
    rw [←hSPeq] at hv
    obtain ⟨w,⟨a,rfl⟩,rfl⟩:=Submodule.mem_map.mp hv
    let w:=unknownGamma666 T a
    have he:τ*(M3CriticalFive.diagMul u w)=b₁*w:=by
      funext i
      by_cases hE:i.val∈oldEmpty666 T
      · have hz:u i=0:=(hu i).mpr hE
        have hb:b₁ i=0:=(Finset.mem_filter.mp hE).2.2
        change τ i*(u i*w i)=b₁ i*w i
        simp [hz,hb]
      · have hn:u i≠0:=fun hz=>hE ((hu i).mp hz)
        change τ i*(u i*w i)=b₁ i*w i
        have hτ:τ i=b₁ i/u i:=by simp [τ,markOld,hE]
        rw [hτ]
        field_simp [hn] <;> ring
    change τ*(M3CriticalFive.diagMul u w)∈B
    rw [he]
    exact ⟨w,⟨a,rfl⟩,rfl⟩
  exact ⟨⟨c,hc0,u,fun i=>rfl,hu,fresh,hfresh,τ,rfl,hSPeq,hmult₀,hmult₁⟩⟩

theorem old_empty_invariant666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (he:(oldEmpty666 R.T).Nonempty) (h3:Module.finrank K (oldGammaSpan666 R.T)=3):
    Nonempty (OldEmptyInvariant666 R.T):=
  old_product_invariant666 R h3 (old_empty_product_rank_three666 R D he (by omega))

namespace OldEmptyInvariant666
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} (D:OldEmptyInvariant666 T)

theorem closed (l:K) (v:OddN→K) (hv:v∈directedOldProduct666 T):
    fibreLin D.τ l v∈directedOldProduct666 T:=
  invariant_fibre_closed666 _ D.τ (fun v hv=>(show directedProduct666 T 1≤directedOldProduct666 T from le_sup_right) (D.secondMultiplier v hv)) l v hv

theorem zero_on_old (D:OldEmptyInvariant666 T) (v:OddN→K) (hv:v∈directedOldProduct666 T)
    (i:OddN) (hi:i.val∈oldEmpty666 T):v i=0:=by
  rw [←D.weightEq] at hv
  obtain ⟨w,hw,rfl⟩:=Submodule.mem_map.mp hv
  change D.u i*w i=0
  rw [(D.uZero i).mpr hi,zero_mul]

end OldEmptyInvariant666

#print axioms old_empty_invariant666
#print axioms OldEmptyInvariant666.closed
#print axioms OldEmptyInvariant666.zero_on_old
end M3Odd222


/-! Exact source body: OddOldEmptyFibre.lean -/

/-! Exact spectral groups of the old-empty rank-three code.  The two
pure coordinate multipliers have independent native images; any
mixed ratio fibre is in the actual unknown-U kernel. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace OldEmptyInvariant666
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} (H:OldEmptyInvariant666 T)

theorem tag_old (i:OddN):H.τ i=H.fresh↔i.val∈oldEmpty666 T:=by
  rw [H.τEq]
  by_cases h:i.val∈oldEmpty666 T
  · simp [markOld,h]
  · simp [markOld,h,H.freshAvoid i]

theorem tag_ratio (i:OddN) (hi:i.val∉oldEmpty666 T):
    H.τ i=unknownBeta666 T 1 i/H.u i:=by rw [H.τEq];simp [markOld,hi]

theorem first_on_fibre (l:K) (v:OddN→K) (hv:v∈directedOldProduct666 T⊓fibreSupported H.τ l):
    (1-H.c*l)•v∈directedProduct666 T 0:=by
  have he:(fun i=>1-H.c*H.τ i)*v=(1-H.c*l)•v:=by
    funext i
    by_cases h:H.τ i=l
    · simp [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,h]
    · have h0:v i=0:=hv.2 i h
      simp [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,h0]
  rw [←he]
  exact H.firstMultiplier v hv.1

theorem second_on_fibre (l:K) (v:OddN→K) (hv:v∈directedOldProduct666 T⊓fibreSupported H.τ l):
    l•v∈directedProduct666 T 1:=by
  have he:H.τ*v=l•v:=by
    funext i
    by_cases h:H.τ i=l
    · simp [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,h]
    · have h0:v i=0:=hv.2 i h
      simp [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,h0]
  rw [←he]
  exact H.secondMultiplier v hv.1

theorem fresh_fibre_zero:
    directedOldProduct666 T⊓fibreSupported H.τ H.fresh=⊥:=by
  apply eq_bot_iff.mpr
  intro v hv
  rw [Submodule.mem_bot]
  funext i
  by_cases hi:H.τ i=H.fresh
  · exact H.zero_on_old v hv.1 i ((H.tag_old i).mp hi)
  · exact hv.2 i hi

theorem projected_mem (l:K) (v:OddN→K) (hv:v∈directedOldProduct666 T):
    fibreLin H.τ l v∈directedOldProduct666 T⊓fibreSupported H.τ l:=
  ⟨H.closed l v hv,fibrePart_supported H.τ v l⟩

theorem fibre_positive (hγ:∀i:OddN,wRow T (basisE 2) i.val≠0)
    (l:K) (hl:l∈M3PlaneFilter.fibreValues H.τ) (hnot:l≠H.fresh):
    1≤Module.finrank K ↥(directedOldProduct666 T⊓fibreSupported H.τ l):=by
  classical
  obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hl
  have hE:i.val∉oldEmpty666 T:=fun hz=>hnot (he.symm.trans ((H.tag_old i).mpr hz))
  have hu:H.u i≠0:=fun hz=>hE ((H.uZero i).mp hz)
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord (hγ i)
  let a:V:=basisE p
  let v:=M3CriticalFive.diagMul H.u (unknownGamma666 T a)
  have hv:v∈directedOldProduct666 T:=by rw [←H.weightEq];exact ⟨unknownGamma666 T a,⟨a,rfl⟩,rfl⟩
  let z:=fibreLin H.τ l v
  have hz:z∈directedOldProduct666 T⊓fibreSupported H.τ l:=H.projected_mem l v hv
  have hz0:z≠0:=by
    intro hh
    have hc:=congrFun hh i
    change fibrePart H.τ l v i=0 at hc
    simp only [fibrePart,he,if_true] at hc
    have hvn:v i≠0:=by
      change H.u i*dotProduct (wRow T (basisE 2) i) a≠0
      apply mul_ne_zero hu
      simpa [a,basisE,dotProduct] using hp
    exact hvn hc
  have hm:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
  rw [finrank_span_singleton hz0] at hm
  exact hm

end OldEmptyInvariant666

set_option maxHeartbeats 600000 in
theorem generic_old_fibre_kernel666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (H:OldEmptyInvariant666 R.T) (l:K) (h0:l≠0) (h1:1-H.c*l≠0)
    (v:OddN→K) (hv:v∈directedOldProduct666 R.T⊓fibreSupported H.τ l):
    v∈(unknownUMap666 R.T).ker:=by
  have hA: v∈directedProduct666 R.T 0:=
    (Submodule.smul_mem_iff _ h1).mp (H.first_on_fibre l v hv)
  have hB: v∈directedProduct666 R.T 1:=
    (Submodule.smul_mem_iff _ h0).mp (H.second_on_fibre l v hv)
  let f:=unknownUMap666 R.T
  have ha:f v∈K∙R.T.U (oddCsolo666 1):=by
    rw [←show (directedProduct666 R.T 0).map f=K∙R.T.U (oddCsolo666 1) from directed_product_image666 R D 0]
    exact ⟨v,hA,rfl⟩
  have hb:f v∈K∙R.T.U (oddCsolo666 0):=by
    rw [←show (directedProduct666 R.T 1).map f=K∙R.T.U (oddCsolo666 0) from directed_product_image666 R D 1]
    exact ⟨v,hB,rfl⟩
  have hpa:R.T.U (oddCsolo666 1)∈pointBank (Q:=Fin 3) (basisE (1:Fin 3):V):=R.oldC_U_point666 1 _ (by decide)
  have hpb:R.T.U (oddCsolo666 0)∈pointBank (Q:=Fin 3) (basisE (0:Fin 3):V):=R.oldC_U_point666 0 _ (by decide)
  have hs:K∙(basisE (0:Fin 3):V)≠K∙basisE 1:=by
    intro he
    exact oddBasisDistinct (K:=K) 0 1 (by decide) (by rw [←he]; exact Submodule.mem_span_singleton_self _)
  have hd:=pointBank_disjoint_of_distinct (Q:=Fin 3) (basisE (0:Fin 3):V) (basisE 1) (oddBasisNZ _) (oddBasisNZ _) hs
  exact Submodule.disjoint_def.mp hd (f v)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hpb hb)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hpa ha)

#print axioms OldEmptyInvariant666.fresh_fibre_zero
#print axioms OldEmptyInvariant666.fibre_positive
#print axioms generic_old_fibre_kernel666
end M3Odd222

