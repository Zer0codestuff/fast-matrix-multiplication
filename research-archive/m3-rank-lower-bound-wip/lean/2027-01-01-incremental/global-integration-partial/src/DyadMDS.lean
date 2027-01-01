import DyadCodeGeometry

/-! Finite active dyad projective rank properties follow from zero-free
five-dimensional products using coordinate cut budgets and Sylvester.
No appeal to projective intersection degrees. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K P R J:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype R] [Fintype J] [DecidableEq J]

theorem dyadCode_comm (a:J→P→K) (b:J→R→K) :
    dyadCode a b=dyadCode b a := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro w ⟨x,hx,y,hy,rfl⟩
    rw [mul_comm]
    exact mul_mem_productSpan hy hx
  · rintro w ⟨x,hx,y,hy,rfl⟩
    rw [mul_comm]
    exact mul_mem_productSpan hy hx

theorem pair_rank_lower {X:Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
    (a:J→X) (ha:∀ j,a j≠0)
    (hpair:∀ j k,j≠k→LinearIndependent K (![a j,a k]:Fin 2→X))
    (H:Finset J) :
    min 2 H.card≤Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)) := by
  classical
  let L:=Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)
  by_cases h2:1<H.card
  · obtain ⟨j,hj,k,hk,hjk⟩:=Finset.one_lt_card.mp h2
    have hspan : Submodule.span K (Set.range (![a j,a k]:Fin 2→X))≤L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,rfl⟩
      fin_cases z
      · exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
      · exact Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩
    have hd := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card (hpair j k hjk),Fintype.card_fin] at hd
    exact le_trans (Nat.min_le_left _ _) hd
  · by_cases h0:H.card=0
    · simp [h0]
    · obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:H.card>0)
      have hspan : K∙a j≤L :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
      have hd:=Submodule.finrank_mono hspan
      rw [finrank_span_singleton (ha j)] at hd
      change min 2 H.card≤Module.finrank K L
      omega

/-- General rank-arithmetic version of the dyad Sylvester independence
test. For every nonempty relation support, the two bank ranks must sum
to more than its size. -/
theorem dyad_independent_of_rank_sum (a:J→P→K) (b:J→R→K)
    (hbudget:∀ H:Finset J,H.card>0→
      H.card <
        Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val))+
        Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈H}=>b j.val))) :
    LinearIndependent K (fun j=>Matrix.vecMulVec (a j) (b j)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  by_contra hci
  let H:=Finset.univ.filter (fun j=>c j≠0)
  have hH : H.card>0 := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hci⟩⟩
  let a' : {j // j∈H}→P→K := fun j=>a j.val
  let b' : {j // j∈H}→R→K := fun j=>b j.val
  let w : {j // j∈H}→K := fun j=>c j.val
  have hw (j:{j // j∈H}):w j≠0 := (Finset.mem_filter.mp j.property).2
  let f:=evalBank b'
  let g:({j // j∈H}→K)→ₗ[K] (P→K):=bankMap (fun j=>w j • a' j)
  have he : g.comp f=0 := by
    apply LinearMap.ext
    intro x
    funext p
    change (∑ j:{j // j∈H},dotProduct (b j.val) x • (c j.val • a j.val)) p=0
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have hsum : (∑ j∈H,c j • Matrix.vecMulVec (a j) (b j))=0 := by
      rw [←hc]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j hj hjH
      have hn:c j=0:=by simpa [H] using hjH
      rw [hn,zero_smul]
    have hh := congrArg (fun M:Matrix P R K=>M.mulVec x p) hsum
    simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.zero_mulVec,Pi.zero_apply] at hh
    have hentry (i:J):(Matrix.vecMulVec (a i) (b i)).mulVec x p=dotProduct (b i) x*a i p := by
      change (∑ r,a i p*b i r*x r)=dotProduct (b i) x*a i p
      simp_rw [mul_assoc,←Finset.mul_sum]
      change a i p*dotProduct (b i) x=dotProduct (b i) x*a i p
      ring
    simp_rw [hentry] at hh
    have he' : (∑ i∈H,c i*(dotProduct (b i) x*a i p)) =
        ∑ i:{i // i∈H},c i.val*(dotProduct (b i.val) x*a i.val p) :=
      Finset.sum_subtype H (fun _=>Iff.rfl) _
    rw [he'] at hh
    convert hh using 1
    congr 1
    funext i
    ring
  have hSyl:=sylvester_dim f g
  rw [evalBank_rank,bankMap_range,weighted_span a' w hw,he,LinearMap.range_zero,finrank_bot,
    add_zero,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hSyl
  have hh:=hbudget H hH
  simp only [a',b'] at hSyl
  omega

theorem triple_dyads_independent (a:J→P→K) (b:J→R→K)
    (ha:∀ j,a j≠0) (hb:∀ j,b j≠0)
    (hpa:∀ j k,j≠k→LinearIndependent K (![a j,a k]:Fin 2→P→K))
    (hpb:∀ j k,j≠k→LinearIndependent K (![b j,b k]:Fin 2→R→K))
    (H:Finset J) (hH:H.card≤3) :
    LinearIndependent K (fun j:{j // j∈H}=>Matrix.vecMulVec (a j.val) (b j.val)) := by
  classical
  apply dyad_independent_of_rank_sum
  intro G hG
  have hG3:G.card≤3 := by
    have hh:=Finset.card_le_univ G
    rw [Fintype.card_coe] at hh
    omega
  have h1:=pair_rank_lower (fun j:{j // j∈H}=>a j.val) (fun j=>ha j.val)
    (fun j k h=>hpa j.val k.val (fun he=>h (Subtype.ext he))) G
  have h2:=pair_rank_lower (fun j:{j // j∈H}=>b j.val) (fun j=>hb j.val)
    (fun j k h=>hpb j.val k.val (fun he=>h (Subtype.ext he))) G
  by_cases hm:G.card≤2
  · rw [Nat.min_eq_right hm] at h1 h2
    omega
  · rw [Nat.min_eq_left (by omega:2≤G.card)] at h1 h2
    omega

/-- Every three first-factor directions must span the physical 3-space:
otherwise its linear annihilator gives a three-dimensional product
inside a five-code with three independent coordinates forced zero. -/
theorem three_first_rank
    (a:J→P→K) (b:J→R→K)
    (hp:Fintype.card P=3) (hr:Fintype.card R=3)
    (he:Module.finrank K (dyadCode a b)=5)
    (hz:∀ x:P→K,∀ y:R→K,x≠0→y≠0→evalBank a x*evalBank b y≠0)
    (H:Finset J) (hH:H.card=3)
    (hli:LinearIndependent K (fun j:{j // j∈H}=>Matrix.vecMulVec (a j.val) (b j.val))) :
    3≤Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)) := by
  classical
  let L:=Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)
  by_contra hL
  change ¬ 3≤Module.finrank K L at hL
  have hAnn:=laneAnnihilator_finrank L
  rw [hp] at hAnn
  have hAnn0:laneAnnihilator L≠⊥ := by
    intro h
    rw [h,finrank_bot] at hAnn
    omega
  obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hAnn0
  have hPnon:Nonempty P:=Fintype.card_pos_iff.mp (by omega)
  have hRnon:Nonempty R:=Fintype.card_pos_iff.mp (by omega)
  have hi:=evalBank_injective_of_zeroFree a b hRnon hz
  have hj:=evalBank_injective_of_zeroFree b a hPnon
    (fun y x hy hx=>by rw [mul_comm];exact hz x y hx hy)
  let u:=evalBank a x
  have hu:u≠0 := fun h=>hx0 (hi (by simpa using h))
  let M:=K∙u
  let D:=(evalBank b).range
  have hM:Module.finrank K M=1:=finrank_span_singleton hu
  have hD:Module.finrank K D=3 := by
    rw [LinearMap.finrank_range_of_inj hj,Module.finrank_fintype_fun_eq_card,hr]
  have hM0:M≠⊥ := by intro hh;rw [hh,finrank_bot] at hM;omega
  have hD0:D≠⊥ := by intro hh;rw [hh,finrank_bot] at hD;omega
  have hMle:M≤(evalBank a).range :=
    (Submodule.span_singleton_le_iff_mem u _).mpr ⟨x,rfl⟩
  have hHopf:=productSpan_finrank_hopf M D hM0 hD0 (fun x hx y hy=>dyad_code_zeroFree a b hz x (hMle hx) y hy)
  have hLle:productSpan M D≤dyadCode a b:=productSpan_mono_left hMle
  have hzM (v:J→K) (hv:v∈M) (i:J) (hi:i∈H):v i=0 := by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hv
    have hh : dotProduct x (a i)=0:=
      (Submodule.mem_dualAnnihilator (dotLin x)).mp hx _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    rw [←hc]
    change c*dotProduct (a i) x=0
    rw [dotProduct_comm,hh,mul_zero]
  have hzL (v:J→K) (hv:v∈productSpan M D) (i:J) (hi:i∈H):v i=0 := by
    have hh:productSpan M D≤(LinearMap.proj i).ker := by
      apply Submodule.span_le.mpr
      rintro w ⟨v,hv,y,hy,rfl⟩
      change v i*y i=0
      rw [hzM v hv i hi,zero_mul]
    exact hh hv
  have hbound:=dyad_zero_subset_budget a b H hli _ hLle hzL
  rw [hM,hD] at hHopf
  rw [hH,he] at hbound
  omega

theorem all_min_three_rank {X:Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
    (a:J→X) (ha:∀ j,a j≠0)
    (hpair:∀ j k,j≠k→LinearIndependent K (![a j,a k]:Fin 2→X))
    (hthree:∀ H:Finset J,H.card=3→
      3≤Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)))
    (H:Finset J) :
    min 3 H.card≤Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)) := by
  by_cases h:H.card≤2
  · have hh:=pair_rank_lower a ha hpair H
    rw [Nat.min_eq_right h] at hh
    rw [Nat.min_eq_right (by omega:H.card≤3)]
    exact hh
  · obtain ⟨G,hG,hG3⟩:=Finset.exists_subset_card_eq (by omega:3≤H.card)
    have hh:=hthree G hG3
    have hle : Submodule.span K (Set.range fun j:{j // j∈G}=>a j.val) ≤
        Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨⟨j.val,hG j.property⟩,rfl⟩
    exact le_trans (Nat.min_le_left _ _) (le_trans hh (Submodule.finrank_mono hle))

theorem rankone_dyad_ne_zero (a:P→K) (b:R→K) (ha:a≠0) (hb:b≠0) :
    Matrix.vecMulVec a b≠0 := by
  intro he
  obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord ha
  obtain ⟨r,hr⟩ := M3Pointcap.exists_nonzero_coord hb
  have hh:=congrFun (congrFun he p) r
  exact mul_ne_zero hp hr hh

theorem zeroFree_dyad_MDS
    (a:J→P→K) (b:J→R→K) (hp:Fintype.card P=3) (hr:Fintype.card R=3)
    (he:Module.finrank K (dyadCode a b)=5)
    (ha:∀ j,a j≠0) (hb:∀ j,b j≠0)
    (hDistinct:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j))
    (hz:∀ x:P→K,∀ y:R→K,x≠0→y≠0→evalBank a x*evalBank b y≠0) :
    (∀ j k,j≠k→a k∉K∙a j) ∧
    (∀ j k,j≠k→b k∉K∙b j) ∧
    (∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val))) ∧
    (∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>b j.val))) := by
  have hall (j k:J) (hjk:j≠k) :
      LinearIndependent K (![Matrix.vecMulVec (a j) (b j),Matrix.vecMulVec (a k) (b k)]:Fin 2→Matrix P R K) :=
    pair_dyad_independent _ _ (rankone_dyad_ne_zero _ _ (ha j) (hb j)) (hDistinct j k hjk)
  have hrev (j k:J) (hjk:j≠k) :
      Matrix.vecMulVec (b k) (a k)∉K∙Matrix.vecMulVec (b j) (a j) := by
    intro hh
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hh
    apply hDistinct j k hjk
    refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
    have h := congrArg Matrix.transpose hc
    ext p r
    have h' := congrFun (congrFun h p) r
    simpa [Matrix.transpose_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using h'
  have hrevPair (j k:J) (hjk:j≠k) :
      LinearIndependent K (![Matrix.vecMulVec (b j) (a j),Matrix.vecMulVec (b k) (a k)]:Fin 2→Matrix R P K) :=
    pair_dyad_independent _ _ (rankone_dyad_ne_zero _ _ (hb j) (ha j)) (hrev j k hjk)
  have he' : Module.finrank K (dyadCode b a)=5 := by rw [dyadCode_comm b a,he]
  have hz' (y:R→K) (x:P→K) (hy:y≠0) (hx:x≠0) :
      evalBank b y*evalBank a x≠0 := by rw [mul_comm];exact hz x y hx hy
  have hsepA (j k:J) (hjk:j≠k):a k∉K∙a j:=
    no_repeated_first_projection a b hp hr he hz j k hjk (ha j) (hall j k hjk)
  have hsepB (j k:J) (hjk:j≠k):b k∉K∙b j:=
    no_repeated_first_projection b a hr hp he' hz' j k hjk (hb j) (hrevPair j k hjk)
  have hpairA (j k:J) (hjk:j≠k):LinearIndependent K (![a j,a k]:Fin 2→P→K) :=
    pair_dyad_independent _ _ (ha j) (hsepA j k hjk)
  have hpairB (j k:J) (hjk:j≠k):LinearIndependent K (![b j,b k]:Fin 2→R→K) :=
    pair_dyad_independent _ _ (hb j) (hsepB j k hjk)
  refine ⟨hsepA,hsepB,all_min_three_rank a ha hpairA ?_,all_min_three_rank b hb hpairB ?_⟩
  · intro H hH
    exact three_first_rank a b hp hr he hz H hH
      (triple_dyads_independent a b ha hb hpairA hpairB H (by omega))
  · intro H hH
    exact three_first_rank b a hr hp he' hz' H hH
      (triple_dyads_independent b a hb ha hpairB hpairA H (by omega))

def dualDyadEval (a:J→P→K) (b:J→R→K) :
    Module.Dual K (Matrix P R K)→ₗ[K] (J→K) where
  toFun φ j:=φ (Matrix.vecMulVec (a j) (b j))
  map_add':=by intro f g; rfl
  map_smul':=by intro c f; rfl

theorem dualDyadEval_range (a:J→P→K) (b:J→R→K) :
    (dualDyadEval a b).range=dyadCode a b := by
  apply le_antisymm
  · rintro w ⟨φ,rfl⟩
    exact dyad_eval_mem a b φ
  · apply Submodule.span_le.mpr
    rintro w ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    let φ:Module.Dual K (Matrix P R K):=(dotLin x).comp (rightApply y)
    refine ⟨φ,?_⟩
    funext j
    change dotProduct x ((Matrix.vecMulVec (a j) (b j)).mulVec y)=
      dotProduct (a j) x*dotProduct (b j) y
    rw [vecMulVec_mulVec_row,dotProduct_smul,dotProduct_comm x (a j)]
    simp [smul_eq_mul,mul_comm]

theorem dualDyadEval_dual (a:J→P→K) (b:J→R→K) :
    dotLin.comp (dualDyadEval a b)=(bankMap (fun j=>Matrix.vecMulVec (a j) (b j))).dualMap := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro c
  change dotProduct (fun j=>φ (Matrix.vecMulVec (a j) (b j))) c =
    φ (∑ j,c j • Matrix.vecMulVec (a j) (b j))
  rw [map_sum]
  simp only [dotProduct,map_smul,smul_eq_mul]
  congr 1
  funext j
  ring

theorem dyadCode_rank_eq_span (a:J→P→K) (b:J→R→K) :
    Module.finrank K (dyadCode a b)=Module.finrank K
      (Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a j) (b j))) := by
  rw [←dualDyadEval_range]
  have hh := (Submodule.equivMapOfInjective _ dotLin_injective (dualDyadEval a b).range).finrank_eq
  rw [←LinearMap.range_comp,dualDyadEval_dual,LinearMap.finrank_range_dualMap_eq_finrank_range,bankMap_range] at hh
  exact hh

#print axioms zeroFree_dyad_MDS
#print axioms dualDyadEval_range
#print axioms dyadCode_rank_eq_span
#print axioms dyadCode_comm
#print axioms pair_rank_lower
#print axioms dyad_independent_of_rank_sum
#print axioms triple_dyads_independent
#print axioms three_first_rank
#print axioms all_min_three_rank
end M3Integration
