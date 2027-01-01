import DyadMDS
/-! General minimal zero-free dyad product lemma: any independent set
of dyads of size at most one factor's physical dimension has independent
projections on that factor. Generalizes the existing MDS3×3 coordinate
cut argument, and also supplies the 3×4 case without a GRS theorem. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K P R J : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype R] [Fintype J] [DecidableEq J]

theorem critical_dyads_factor_rank (a:J→P→K) (b:J→R→K)
    (hp:0<Fintype.card P) (hr:0<Fintype.card R)
    (he:Module.finrank K (dyadCode a b)+1=Fintype.card P+Fintype.card R)
    (hz:∀ x:P→K,∀ y:R→K,x≠0→y≠0→evalBank a x*evalBank b y≠0)
    (H:Finset J) (hH:H.card≤Fintype.card P)
    (hli:LinearIndependent K (fun j:{j // j∈H}=>Matrix.vecMulVec (a j.val) (b j.val))) :
    H.card≤Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)) := by
  classical
  let L:=Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)
  change H.card≤Module.finrank K L
  by_contra! hL
  have hPnon:Nonempty P:=Fintype.card_pos_iff.mp hp
  have hRnon:Nonempty R:=Fintype.card_pos_iff.mp hr
  have hi:=evalBank_injective_of_zeroFree a b hRnon hz
  have hj:=evalBank_injective_of_zeroFree b a hPnon
    (fun y x hy hx=>by rw [mul_comm];exact hz x y hx hy)
  let M:=(laneAnnihilator L).map (evalBank a)
  let D:=(evalBank b).range
  have hM:Module.finrank K M+Module.finrank K L=Fintype.card P := by
    change Module.finrank K ((laneAnnihilator L).map (evalBank a))+Module.finrank K L=_
    rw [←(Submodule.equivMapOfInjective _ hi (laneAnnihilator L)).finrank_eq]
    have hh := laneAnnihilator_finrank L
    omega
  have hD:Module.finrank K D=Fintype.card R := by
    rw [LinearMap.finrank_range_of_inj hj,Module.finrank_fintype_fun_eq_card]
  have hM0:M≠⊥ := by intro hh;rw [hh,finrank_bot] at hM;omega
  have hD0:D≠⊥ := by intro hh;rw [hh,finrank_bot] at hD;omega
  have hMle:M≤(evalBank a).range := by
    rintro x ⟨v,hv,rfl⟩
    exact ⟨v,rfl⟩
  have hHopf:=productSpan_finrank_hopf M D hM0 hD0 (fun x hx y hy=>dyad_code_zeroFree a b hz x (hMle hx) y hy)
  have hLle:productSpan M D≤dyadCode a b:=productSpan_mono_left hMle
  have hzM (v:J→K) (hv:v∈M) (i:J) (hi:i∈H):v i=0 := by
    obtain ⟨x,hx,rfl⟩:=hv
    have hh : dotProduct x (a i)=0:=
      (Submodule.mem_dualAnnihilator (dotLin x)).mp hx _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    change dotProduct (a i) x=0
    rw [dotProduct_comm,hh]
  have hzL (v:J→K) (hv:v∈productSpan M D) (i:J) (hi:i∈H):v i=0 := by
    have hh:productSpan M D≤(LinearMap.proj i).ker := by
      apply Submodule.span_le.mpr
      rintro w ⟨v,hv,y,hy,rfl⟩
      change v i*y i=0
      rw [hzM v hv i hi,zero_mul]
    exact hh hv
  have hbound:=dyad_zero_subset_budget a b H hli _ hLle hzL
  omega

theorem critical_pair_dyads_independent (a:J→P→K) (b:J→R→K)
    (ha:∀ j,a j≠0) (hb:∀ j,b j≠0)
    (hd:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j))
    (j k:J) (hjk:j≠k) :
    LinearIndependent K (fun i:{i // i∈({j,k}:Finset J)}=>Matrix.vecMulVec (a i.val) (b i.val)) := by
  classical
  let H:Finset J:={j,k}
  have hH:H.card=2 := by simp [H,hjk]
  have hpair := pair_dyad_independent _ _ (rankone_dyad_ne_zero _ _ (ha j) (hb j)) (hd j k hjk)
  have hspan : Set.range (fun i:{i // i∈H}=>Matrix.vecMulVec (a i.val) (b i.val)) =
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
  change LinearIndependent K (fun i:{i // i∈H}=>Matrix.vecMulVec (a i.val) (b i.val))
  rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_coe,hH,hspan]
  change 2=Module.finrank K (Submodule.span K (Set.range (![Matrix.vecMulVec (a j) (b j),Matrix.vecMulVec (a k) (b k)]:Fin 2→Matrix P R K)))
  rw [finrank_span_eq_card hpair,Fintype.card_fin]

theorem critical_pair_factor_independent (a:J→P→K) (b:J→R→K)
    (hp:2≤Fintype.card P) (hr:0<Fintype.card R)
    (he:Module.finrank K (dyadCode a b)+1=Fintype.card P+Fintype.card R)
    (hz:∀ x:P→K,∀ y:R→K,x≠0→y≠0→evalBank a x*evalBank b y≠0)
    (ha:∀ j,a j≠0) (hb:∀ j,b j≠0)
    (hd:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j))
    (j k:J) (hjk:j≠k) : LinearIndependent K (![a j,a k]:Fin 2→P→K) := by
  classical
  let H:Finset J:={j,k}
  have hH:H.card=2 := by simp [H,hjk]
  have hbnd := critical_dyads_factor_rank a b (by omega) hr he hz H (by omega)
    (critical_pair_dyads_independent a b ha hb hd j k hjk)
  have hspan : Set.range (fun i:{i // i∈H}=>a i.val)=Set.range (![a j,a k]:Fin 2→P→K) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      rcases Finset.mem_insert.mp i.property with hi|hi
      · exact ⟨0,by simp [hi]⟩
      · exact ⟨1,by simp [Finset.mem_singleton.mp hi]⟩
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact ⟨⟨j,by simp [H]⟩,rfl⟩
      · exact ⟨⟨k,by simp [H]⟩,rfl⟩
  rw [hH,hspan] at hbnd
  apply pair_dyad_independent _ _ (ha j)
  intro hk
  have hle : Submodule.span K (Set.range (![a j,a k]:Fin 2→P→K))≤K∙a j := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.mem_span_singleton_self _
    · exact hk
  have hh := Submodule.finrank_mono hle
  rw [finrank_span_singleton (ha j)] at hh
  omega

#print axioms critical_dyads_factor_rank
#print axioms critical_pair_factor_independent
end M3Integration
