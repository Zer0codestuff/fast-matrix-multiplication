import FiniteDyadAtomization
import HopfBound

/-! Elementary zero-free code geometry behind the finite Segre group
classification: independent dyads give independent coordinate probes;
a repeated projection contradicts the Hopf bound after one physical
annihilator. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K P R J:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype R] [Fintype J] [DecidableEq J]

def dyadCode (a:J→P→K) (b:J→R→K) : Submodule K (J→K) :=
  productSpan (evalBank a).range (evalBank b).range

theorem dyad_coordinate_mem (a:J→P→K) (b:J→R→K) (p:P) (r:R) :
    (fun j=>a j p*b j r)∈dyadCode a b := by
  classical
  have ha : (fun j=>a j p)∈(evalBank a).range := by
    refine ⟨Pi.single p 1,?_⟩
    funext j
    change dotProduct (a j) (Pi.single p 1)=a j p
    rw [dotProduct_comm,single_dotProduct,one_mul]
  have hb : (fun j=>b j r)∈(evalBank b).range := by
    refine ⟨Pi.single r 1,?_⟩
    funext j
    change dotProduct (b j) (Pi.single r 1)=b j r
    rw [dotProduct_comm,single_dotProduct,one_mul]
  exact mul_mem_productSpan ha hb

theorem dyad_eval_mem (a:J→P→K) (b:J→R→K)
    (φ:Module.Dual K (Matrix P R K)) :
    (fun j=>φ (Matrix.vecMulVec (a j) (b j)))∈dyadCode a b := by
  classical
  have he (i:J) : Matrix.vecMulVec (a i) (b i)=
      ∑ p:P,∑ r:R,(a i p*b i r) • Matrix.single p r (1:K) := by
    ext p r
    simp [Matrix.vecMulVec_apply,Matrix.sum_apply,Matrix.single_apply,ite_and,eq_comm,smul_eq_mul]
  have hφ : (fun i=>φ (Matrix.vecMulVec (a i) (b i)))=
      ∑ p:P,∑ r:R,φ (Matrix.single p r (1:K)) • (fun i=>a i p*b i r) := by
    funext i
    rw [he]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_apply,Pi.smul_apply]
    congr 1
    funext p
    congr 1
    funext r
    ring
  rw [hφ]
  exact Submodule.sum_mem _ (fun p _=>Submodule.sum_mem _ (fun r _=>
    Submodule.smul_mem _ _ (dyad_coordinate_mem a b p r)))

def restrictionMap (H:Finset J) : (J→K)→ₗ[K] ({j // j∈H}→K) where
  toFun x j:=x j.val
  map_add':=by intro x y; rfl
  map_smul':=by intro c x; rfl

theorem dyad_restriction_surjective (a:J→P→K) (b:J→R→K) (H:Finset J)
    (hli:LinearIndependent K (fun j:{j // j∈H}=>Matrix.vecMulVec (a j.val) (b j.val))) :
    Function.Surjective ((restrictionMap (K:=K) H).domRestrict (dyadCode a b)) := by
  classical
  let f := (restrictionMap (K:=K) H).domRestrict (dyadCode a b)
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_iff'.mpr
  intro y
  have he : (∑ j:{j // j∈H},y j • Pi.single j (1:K))=y := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  rw [←he]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  obtain ⟨φ,hφ,hzero⟩:=independent_family_selector
    (fun j:{j // j∈H}=>Matrix.vecMulVec (a j.val) (b j.val)) hli j
  let c := φ (Matrix.vecMulVec (a j.val) (b j.val))
  refine ⟨⟨c⁻¹ • (fun i=>φ (Matrix.vecMulVec (a i) (b i))),
    (dyadCode a b).smul_mem _ (dyad_eval_mem a b φ)⟩,?_⟩
  funext k
  change c⁻¹*φ (Matrix.vecMulVec (a k.val) (b k.val))=(Pi.single j (1:K):{j // j∈H}→K) k
  by_cases hkj:k=j
  · subst k
    simp [c,hφ]
  · rw [hzero k hkj,mul_zero]
    simp [Pi.single_apply,hkj]

theorem dyad_zero_subset_budget (a:J→P→K) (b:J→R→K) (H:Finset J)
    (hli:LinearIndependent K (fun j:{j // j∈H}=>Matrix.vecMulVec (a j.val) (b j.val)))
    (L:Submodule K (J→K)) (hL:L≤dyadCode a b)
    (hz:∀ x∈L,∀ j∈H,x j=0) :
    Module.finrank K L+H.card≤Module.finrank K (dyadCode a b) := by
  let X:=dyadCode a b
  let f: X→ₗ[K] ({j // j∈H}→K):=(restrictionMap (K:=K) H).domRestrict X
  have hf:=dyad_restriction_surjective a b H hli
  have hh:=LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hh
  have he : L≤f.ker.map X.subtype := by
    intro x hx
    refine ⟨⟨x,hL hx⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    exact hz x hx j.val j.property
  have hdim:=Submodule.finrank_mono he
  rw [←(Submodule.equivMapOfInjective X.subtype Subtype.val_injective f.ker).finrank_eq] at hdim
  change H.card + Module.finrank K f.ker = Module.finrank K (dyadCode a b) at hh
  omega

theorem evalBank_injective_of_zeroFree (a:J→P→K) (b:J→R→K)
    (hR:Nonempty R)
    (hz:∀ x:P→K,∀ y:R→K,x≠0→y≠0→evalBank a x*evalBank b y≠0) :
    Function.Injective (evalBank a) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  change x=0
  by_contra hn
  classical
  let r:R:=Classical.choice hR
  let y:R→K:=Pi.single r 1
  have hy:y≠0 := by simp [y]
  exact hz x y hn hy (by rw [LinearMap.mem_ker.mp hx,zero_mul])

theorem dyad_code_zeroFree (a:J→P→K) (b:J→R→K)
    (hz:∀ x:P→K,∀ y:R→K,x≠0→y≠0→evalBank a x*evalBank b y≠0) :
    ∀ x∈(evalBank a).range,∀ y∈(evalBank b).range,x≠0→y≠0→x*y≠0 := by
  rintro x ⟨u,rfl⟩ y ⟨v,rfl⟩ hu hv
  apply hz
  · intro he
    exact hu (by rw [he,map_zero])
  · intro he
    exact hv (by rw [he,map_zero])

theorem pair_dyad_independent {X:Type*} [AddCommGroup X] [Module K X]
    (x y:X) (hx:x≠0) (hy:y∉K∙x) :
    LinearIndependent K (![x,y]:Fin 2→X) := by
  apply (LinearIndependent.pair_iff' hx).mpr
  intro c he
  exact hy (Submodule.mem_span_singleton.mpr ⟨c,he⟩)

/-- A pair of independent dyads cannot share a first-factor projective
line inside a zero-free five-dimensional dyad code. -/
theorem no_repeated_first_projection
    (a:J→P→K) (b:J→R→K)
    (hp:Fintype.card P=3) (hr:Fintype.card R=3)
    (he:Module.finrank K (dyadCode a b)=5)
    (hz:∀ x:P→K,∀ y:R→K,x≠0→y≠0→evalBank a x*evalBank b y≠0)
    (j k:J) (hjk:j≠k) (ha:a j≠0)
    (hpair:LinearIndependent K (![Matrix.vecMulVec (a j) (b j),Matrix.vecMulVec (a k) (b k)]:Fin 2→Matrix P R K)) :
    a k∉K∙a j := by
  classical
  intro hprop
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hprop
  have hPnon:Nonempty P:=Fintype.card_pos_iff.mp (by omega)
  have hRnon:Nonempty R:=Fintype.card_pos_iff.mp (by omega)
  have hi:=evalBank_injective_of_zeroFree a b hRnon hz
  have hj:=evalBank_injective_of_zeroFree b a hPnon
    (fun y x hy hx=>by rw [mul_comm];exact hz x y hx hy)
  let M:=(dotLin (a j)).ker.map (evalBank a)
  let D:=(evalBank b).range
  have hM:Module.finrank K M=2 := by
    rw [←(Submodule.equivMapOfInjective _ hi (dotLin (a j)).ker).finrank_eq]
    exact linearForm_ker_finrank_two _ (dotLin_ne_zero_of_ne_zero _ ha) hp
  have hD:Module.finrank K D=3 := by
    rw [LinearMap.finrank_range_of_inj hj,Module.finrank_fintype_fun_eq_card,hr]
  have hM0:M≠⊥ := by intro hh;rw [hh,finrank_bot] at hM;omega
  have hD0:D≠⊥ := by intro hh;rw [hh,finrank_bot] at hD;omega
  have hMle:M≤(evalBank a).range := by
    rintro x ⟨v,hv,rfl⟩
    exact ⟨v,rfl⟩
  have hL:=productSpan_finrank_hopf M D hM0 hD0 (fun x hx y hy=>dyad_code_zeroFree a b hz x (hMle hx) y hy)
  have hLle:productSpan M D≤dyadCode a b:=productSpan_mono_left hMle
  let H:Finset J:={j,k}
  have hH:H.card=2 := by simp [H,hjk]
  have hHi : LinearIndependent K (fun i:{i // i∈H}=>Matrix.vecMulVec (a i.val) (b i.val)) := by
    have he : Set.range (fun i:{i // i∈H}=>Matrix.vecMulVec (a i.val) (b i.val)) =
      Set.range (![Matrix.vecMulVec (a j) (b j),Matrix.vecMulVec (a k) (b k)]:Fin 2→Matrix P R K) := by
      ext X
      constructor
      · rintro ⟨i,rfl⟩
        rcases Finset.mem_insert.mp i.property with hi|hi
        · exact ⟨0,by simp [hi]⟩
        · exact ⟨1,by simp [Finset.mem_singleton.mp hi]⟩
      · rintro ⟨i,rfl⟩
        fin_cases i
        · exact ⟨⟨j,by simp [H]⟩,rfl⟩
        · exact ⟨⟨k,by simp [H]⟩,rfl⟩
    rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_coe,hH,he]
    change 2 = Module.finrank K (Submodule.span K (Set.range (![Matrix.vecMulVec (a j) (b j),Matrix.vecMulVec (a k) (b k)]:Fin 2→Matrix P R K)))
    rw [finrank_span_eq_card hpair,Fintype.card_fin]
  have hzM (x:J→K) (hx:x∈M) (i:J) (hi:i∈H):x i=0 := by
    obtain ⟨v,hv,rfl⟩:=hx
    have hv0:dotProduct (a j) v=0:=hv
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hv0
    · have hk:i=k:=Finset.mem_singleton.mp hi
      subst i
      change dotProduct (a k) v=0
      rw [←hc,smul_dotProduct,hv0,smul_zero]
  have hzL (x:J→K) (hx:x∈productSpan M D) (i:J) (hi:i∈H):x i=0 := by
    have hh:productSpan M D≤(LinearMap.proj i).ker := by
      apply Submodule.span_le.mpr
      rintro w ⟨x,hx,y,hy,rfl⟩
      change x i*y i=0
      rw [hzM x hx i hi,zero_mul]
    exact hh hx
  have hbound:=dyad_zero_subset_budget a b H hHi _ hLle hzL
  rw [hM,hD] at hL
  rw [hH,he] at hbound
  omega

#print axioms dyad_coordinate_mem
#print axioms dyad_eval_mem
#print axioms dyad_restriction_surjective
#print axioms dyad_zero_subset_budget
#print axioms evalBank_injective_of_zeroFree
#print axioms dyad_code_zeroFree
#print axioms no_repeated_first_projection
end M3Integration
