import CommonImageShiftRows
import FullSplitTwoFull

/-! Any full-U site in a normalized scalar-shift family over a
constant-rank-two common-image normal plane is impossible. The
argument uses two other distinct scalar forms, not a simultaneous
diagonal classification of every class. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K J:Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

theorem normal_plane_commonImage_shift_noFull
    (L:Submodule K (MatThree K)) (hL:Module.finrank K L=2)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2)
    (hImage:∀ X:L,X≠0→X.val.mulVecLin.range=H)
    (lam:J→Module.Dual K L) (Z:L→MatThree K) (U V:J→MatThree K)
    (hResp:∀ j X,V j*X.val*U j=Z X+lam j X • (1:MatThree K))
    (hSeparate:∀ X:L,X≠0→∀ j:J,∃ l:J,lam l X≠lam j X) :
    ∀ j,(U j).rank≤2 := by
  intro j
  by_contra! hU
  have hU3:(U j).rank=3:=by have hh:=Matrix.rank_le_card_width (U j);rw [Fintype.card_fin] at hh;omega
  have hUd:=full_rank_three_det_ne_zero (U j) hU3
  have hY(k:J):∃ y:Fin 3→K,y≠0∧∀ X:L,Matrix.vecMul y (Z X)=-(lam k X) • y := by
    let Hk:=H.map (V k).mulVecLin
    have hh:Module.finrank K Hk≤2:=by
      have h:=Submodule.finrank_map_le (f:=(V k).mulVecLin) (p:=H)
      rw [hH] at h
      exact h
    have hn:Hk≠⊤:=by intro he;rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh;omega
    obtain ⟨x,hx⟩:∃ x:Fin 3→K,x∉Hk:=by
      by_contra! h
      exact hn (top_le_iff.mp (fun x _=>h x))
    obtain ⟨f,hfx,hker⟩:=Submodule.exists_le_ker_of_notMem hx
    obtain ⟨y,hy⟩:=dotLin_surjective f
    have hy0:y≠0:=by
      intro h
      apply hfx
      rw [←hy,h]
      simp [dotLin,dotProduct]
    refine ⟨y,hy0,?_⟩
    intro X
    have he:Matrix.vecMul y (V k*X.val*U k)=0 := by
      by_cases hz:X=0
      · rw [hz];simp
      · funext p
        have hmem:(fun q=>(V k*X.val*U k) q p)∈Hk := by
          let a:Fin 3→K:=fun q=>U k q p
          have ha:(X.val).mulVec a∈H:=by rw [←hImage X hz];exact ⟨a,rfl⟩
          refine ⟨X.val.mulVec a,ha,?_⟩
          funext q
          change (V k).mulVec (X.val.mulVec a) q=(V k*X.val*U k) q p
          rw [Matrix.mulVec_mulVec]
          rfl
        have hh:=LinearMap.mem_ker.mp (hker hmem)
        rw [←hy] at hh
        exact hh
    rw [hResp,Matrix.vecMul_add,Matrix.vecMul_smul,Matrix.vecMul_one] at he
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left he
  choose y hy0 hy using hY
  obtain ⟨x,hx,hx0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (show L≠⊥ by intro he;rw [he,finrank_bot] at hL;omega)
  let X:L:=⟨x,hx⟩
  have hX:X≠0:=fun he=>hx0 (congrArg Subtype.val he)
  obtain ⟨k,hk⟩:=hSeparate X hX j
  have hkj:lam k≠lam j:=fun he=>hk (congrArg (fun f:Module.Dual K L=>f X) he)
  let f:Module.Dual K L:=lam k-lam j
  have hf:f≠0:=sub_ne_zero.mpr hkj
  have hker:f.ker≠⊥ := by
    intro he
    have h:=f.finrank_range_add_finrank_ker
    have hh:=Submodule.finrank_le f.range
    rw [Module.finrank_self] at hh
    rw [he,finrank_bot,hL] at h
    omega
  obtain ⟨Y,hYker,hY0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hYeq:lam k Y=lam j Y:=sub_eq_zero.mp hYker
  obtain ⟨l,hl⟩:=hSeparate Y hY0 j
  have hlj:lam l≠lam j:=fun he=>hl (congrArg (fun f:Module.Dual K L=>f Y) he)
  have hlk:lam l≠lam k:=fun he=>hl ((congrArg (fun f:Module.Dual K L=>f Y) he).trans hYeq)
  let lam3:Fin 3→Module.Dual K L:=![lam j,lam k,lam l]
  let y3:Fin 3→Fin 3→K:=![y j,y k,y l]
  have hli3:Function.Injective lam3:=by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp [lam3] at he ⊢
    all_goals first | exact hkj he | exact hkj he.symm | exact hlj he | exact hlj he.symm | exact hlk he | exact hlk he.symm
  let Pair:={p:Fin 3×Fin 3 // p.1≠p.2}
  let diff:Pair→Module.Dual K L:=fun p=>lam3 p.val.1-lam3 p.val.2
  obtain ⟨X0,hX0⟩:=finite_linear_forms_avoid diff (fun p=>sub_ne_zero.mpr (fun he=>p.property (hli3 he)))
  have ht:Function.Injective (fun i:Fin 3=>-(lam3 i X0)) := by
    intro a b he
    by_contra hn
    apply hX0 ⟨(a,b),hn⟩
    exact sub_eq_zero.mpr (neg_injective he)
  have hyI:LinearIndependent K y3:=distinct_left_eigenrows_independent (Z X0) (fun i=>-(lam3 i X0)) ht y3
    (fun i=>by fin_cases i <;> simp [y3,hy0])
    (fun i=>by fin_cases i <;> simp [y3,lam3,hy])
  let A(X:L):MatThree K:=Z X+lam j X • (1:MatThree K)
  have hr0:2≤(A X0).rank := by
    let q:Fin 2→Fin 3:=![1,2]
    have hq:Function.Injective q := by intro a b he;fin_cases a <;> fin_cases b <;> simp [q] at he ⊢
    apply fixed_eigenrows_shift_rank_ge_two (Z X0) (lam j X0) (y3 ∘ q) (hyI.comp q hq)
      (![lam j X0-lam k X0,lam j X0-lam l X0]:Fin 2→K)
    · intro i
      fin_cases i
      · exact hX0 ⟨(0,1),by decide⟩
      · exact hX0 ⟨(0,2),by decide⟩
    · intro i
      fin_cases i <;> simp [q,y3,Matrix.vecMul_add,Matrix.vecMul_smul,Matrix.vecMul_one,hy,sub_smul,sub_eq_add_neg,add_smul,neg_smul,add_comm]
  have hX00:X0≠0:=by
    intro he
    have hh:=hX0 ⟨(0,1),by decide⟩
    simp [he,diff] at hh
  let Hk:=H.map (V j).mulVecLin
  have hAmap(X:L):(A X).mulVecLin.range≤Hk := by
    rintro z ⟨v,rfl⟩
    by_cases hz:X=0
    · have he:=hResp j X
      change V j*X.val*U j=A X at he
      rw [←he,hz]
      simp
    · have hmem:X.val.mulVec ((U j).mulVec v)∈H:=by rw [←hImage X hz];exact ⟨_,rfl⟩
      refine ⟨_,hmem,?_⟩
      rw [show A X=V j*X.val*U j from (hResp j X).symm]
      change (V j).mulVec (X.val.mulVec ((U j).mulVec v))=(V j*X.val*U j).mulVec v
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have hHk:Module.finrank K Hk=2 := by
    have hdim:=Submodule.finrank_mono (hAmap X0)
    rw [Matrix.finrank_range_mulVecLin] at hdim
    have hh:=Submodule.finrank_map_le (f:=(V j).mulVecLin) (p:=H)
    rw [hH] at hh
    change Module.finrank K Hk≤2 at hh
    change Module.finrank K Hk=2
    omega
  have hr(Y:L)(hY:Y≠0):(A Y).rank=2 := by
    rw [show A Y=V j*Y.val*U j from (hResp j Y).symm,Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hUd,
      ←Matrix.finrank_range_mulVecLin,Matrix.mulVecLin_mul,LinearMap.range_comp,hImage Y hY]
    exact hHk
  have hsmall:(A Y).rank≤1 := by
    let q:Fin 2→Fin 3:=![0,1]
    have hq:Function.Injective q := by intro a b he;fin_cases a <;> fin_cases b <;> simp [q] at he ⊢
    apply fixed_eigenrows_shift_rank_le_one (Z Y) (lam j Y) (y3 ∘ q) (hyI.comp q hq)
    intro i
    fin_cases i <;> simp [q,y3,Matrix.vecMul_add,Matrix.vecMul_smul,Matrix.vecMul_one,hy,hYeq,neg_smul]
  have hbad:=hr Y hY0
  omega

set_option pp.fullNames true
#print axioms normal_plane_commonImage_shift_noFull
end M3Integration
