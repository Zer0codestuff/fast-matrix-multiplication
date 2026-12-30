import PlaneNineData
import DiagonalSplitter

/-! Exact exterior-bank identities at a hypothetical nine-label plane.
No sharp point capacity or sharp plane theorem is assumed. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def exteriorW (T : MatrixTape K P Q S I) (G : Finset I) : Submodule K (Matrix S P K) :=
  labelSpan (K:=K) T.W G

theorem outside_beta_injective [DecidableEq I]
    {T : MatrixTape K P Q S I} (hT:T.BrentExact)
    (H:Submodule K (P→K)) (G:Finset I) (hG:planeGroup T H G)
    (k:P→K) (hk:k∈laneAnnihilator H) (hk0:k≠0) :
    Function.Injective (betaRestrict T (Finset.univ \ G)) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro B hB
  have hβ := LinearMap.mem_ker.mp hB
  have hzero (eta:Q→K) : B * outerColumnLin eta k=0 := by
    rw [←hT.mul_eq]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hiG:i∈G
    · rw [alpha_plane_zero T H G hG k hk eta i hiG,zero_mul,zero_smul]
    · have hbi:T.beta B i=0 := congrFun hβ ⟨i,Finset.mem_sdiff.mpr ⟨hi,hiG⟩⟩
      simp [hbi]
  obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord hk0
  change B=0
  ext s q
  have hh := congrFun (congrFun (hzero (Pi.single q (1:K))) s) p
  change (∑ j,B s j*((Pi.single q (1:K):Q→K) j*k p))=0 at hh
  simp only [Pi.single_apply,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hh
  simp at hh
  exact hh.resolve_right hp

theorem outside_beta_rank [DecidableEq I]
    {T : MatrixTape K P Q S I} (hT:T.BrentExact)
    (H:Submodule K (P→K)) (G:Finset I) (hG:planeGroup T H G)
    (k:P→K) (hk:k∈laneAnnihilator H) (hk0:k≠0) :
    Module.finrank K (betaRestrict T (Finset.univ \ G)).range=
      Fintype.card S*Fintype.card Q := by
  rw [LinearMap.finrank_range_of_inj (outside_beta_injective hT H G hG k hk hk0),
    Module.finrank_matrix,Module.finrank_self,mul_one]

theorem exterior_native_mem [DecidableEq I]
    {T : MatrixTape K P Q S I} (hT:T.BrentExact)
    (H:Submodule K (P→K)) (G:Finset I) (hG:planeGroup T H G)
    (k:P→K) (hk:k∈laneAnnihilator H) (eta:Q→K) (B:Matrix S Q K) :
    B*outerColumnLin eta k ∈ exteriorW T (Finset.univ \ G) := by
  classical
  rw [←hT.mul_eq]
  apply Submodule.sum_mem
  intro i hi
  by_cases hiG:i∈G
  · rw [alpha_plane_zero T H G hG k hk eta i hiG,zero_mul,zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨i,Finset.mem_sdiff.mpr ⟨hi,hiG⟩⟩,rfl⟩

theorem outerRight_injective (k:P→K) (hk:k≠0) :
    Function.Injective (outerRightLin (K:=K) (P:=S) k) := by
  obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord hk
  intro a b hab
  funext s
  have he := congrFun (congrFun hab s) p
  change a s*k p=b s*k p at he
  exact mul_right_cancel₀ hp he

theorem outerRight_range_finrank (k:P→K) (hk:k≠0) :
    Module.finrank K (outerRightLin (K:=K) (P:=S) k).range = Fintype.card S := by
  rw [LinearMap.finrank_range_of_inj (outerRight_injective (S:=S) k hk),
    Module.finrank_fintype_fun_eq_card]

theorem exterior_rowBank [Nonempty Q] [DecidableEq I]
    {T : MatrixTape K P Q S I} (hT:T.BrentExact)
    (H:Submodule K (P→K)) (G:Finset I) (hG:planeGroup T H G)
    (k:P→K) (hk:k∈laneAnnihilator H) :
    (outerRightLin (K:=K) (P:=S) k).range ≤ exteriorW T (Finset.univ \ G) := by
  classical
  intro W hW
  obtain ⟨s,rfl⟩ := hW
  let q:Q := Classical.choice inferInstance
  let B:Matrix S Q K := outerRightLin (Pi.single q (1:K)) s
  have he : B*outerColumnLin (Pi.single q (1:K)) k = outerRightLin k s := by
    ext i p
    change (∑ j,s i * (Pi.single q (1:K):Q→K) j *
      ((Pi.single q (1:K):Q→K) j*k p))=s i*k p
    simp [Pi.single_apply,mul_ite,ite_mul]
  rw [←he]
  exact exterior_native_mem hT H G hG k hk _ _

theorem planeOutput_surjective (a b:P→K)
    (hli:LinearIndependent K (![a,b]:Fin 2→P→K)) :
    Function.Surjective (planeOutput (K:=K) (S:=S) a b) := by
  obtain ⟨ap,bp,hpa,hpb,hqa,hqb⟩ := dual_pair a b hli
  intro v
  refine ⟨outerRightLin ap v.1+outerRightLin bp v.2,?_⟩
  apply Prod.ext
  · funext s
    change ∑ p,(v.1 s*ap p+v.2 s*bp p)*a p = v.1 s
    simp_rw [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    change v.1 s*dotProduct ap a + v.2 s*dotProduct bp a = v.1 s
    simp [hpa,hqa]
  · funext s
    change ∑ p,(v.1 s*ap p+v.2 s*bp p)*b p = v.2 s
    simp_rw [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    change v.1 s*dotProduct ap b + v.2 s*dotProduct bp b = v.2 s
    simp [hpb,hqb]

theorem planeOutput_ker_finrank_three (a b:P→K)
    (hli:LinearIndependent K (![a,b]:Fin 2→P→K))
    (hp:Fintype.card P=3) (hs:Fintype.card S=3) :
    Module.finrank K (planeOutput (K:=K) (S:=S) a b).ker=3 := by
  have hf := LinearMap.finrank_range_add_finrank_ker (planeOutput (K:=K) (S:=S) a b)
  rw [LinearMap.range_eq_top.mpr (planeOutput_surjective (S:=S) a b hli),finrank_top,
    Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Module.finrank_matrix,
    Module.finrank_self,mul_one,hp,hs] at hf
  omega

theorem rowBank_le_planeOutput_ker (a b k:P→K)
    (hka:dotProduct k a=0) (hkb:dotProduct k b=0) :
    (outerRightLin (K:=K) (P:=S) k).range≤(planeOutput (K:=K) (S:=S) a b).ker := by
  rintro W ⟨s,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply Prod.ext
  · funext i
    change ∑ p,s i*k p*a p=0
    simp_rw [mul_assoc,←Finset.mul_sum]
    change s i*dotProduct k a=0
    simp [hka]
  · funext i
    change ∑ p,s i*k p*b p=0
    simp_rw [mul_assoc,←Finset.mul_sum]
    change s i*dotProduct k b=0
    simp [hkb]

theorem planeOutput_ker_eq_rowBank (a b k:P→K)
    (hli:LinearIndependent K (![a,b]:Fin 2→P→K))
    (hp:Fintype.card P=3) (hs:Fintype.card S=3)
    (hk0:k≠0) (hka:dotProduct k a=0) (hkb:dotProduct k b=0) :
    (planeOutput (K:=K) (S:=S) a b).ker=(outerRightLin (K:=K) (P:=S) k).range := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (rowBank_le_planeOutput_ker a b k hka hkb)
  rw [planeOutput_ker_finrank_three a b hli hp hs,outerRight_range_finrank k hk0,hs]

theorem exteriorW_map_planeOutput [DecidableEq I] (T:MatrixTape K P Q S I)
    (G:Finset I) (a b:P→K) :
    (exteriorW T (Finset.univ \ G)).map (planeOutput a b)=exteriorProjection T G a b := by
  unfold exteriorW exteriorProjection labelSpan
  rw [Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨T.W i,⟨i,rfl⟩,rfl⟩

/-- Exterior W has dimension six: the three-dimensional physical
rowbank is its entire projection kernel, and the image has dimension three. -/
theorem exteriorW_finrank_six [Nonempty Q] [DecidableEq I]
    {T : MatrixTape K P Q S I} (hT:T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) (H:Submodule K (P→K))
    (G:Finset I) (hG:planeGroup T H G) (h9:G.card=9)
    (a b k:P→K) (ha:a∈H) (hb:b∈H)
    (hli:LinearIndependent K (![a,b]:Fin 2→P→K))
    (hk:k∈laneAnnihilator H) (hk0:k≠0) :
    Module.finrank K (exteriorW T (Finset.univ \ G))=6 := by
  obtain ⟨hD,_,_,_⟩ := plane_nine_dimensions hT hp hq hs hr H G hG h9 a b k ha hb hli hk hk0
  let E := exteriorW T (Finset.univ \ G)
  let f := (planeOutput a b).domRestrict E
  have hka := (Submodule.mem_dualAnnihilator (dotLin k)).mp hk a ha
  have hkb := (Submodule.mem_dualAnnihilator (dotLin k)).mp hk b hb
  have hkE : (planeOutput (K:=K) (S:=S) a b).ker ≤ E := by
    rw [planeOutput_ker_eq_rowBank a b k hli hp hs hk0 hka hkb]
    exact exterior_rowBank hT H G hG k hk
  have he : f.ker.map E.subtype=(planeOutput (K:=K) (S:=S) a b).ker := by
    ext W
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hw
      exact ⟨⟨W,hkE hw⟩,hw,rfl⟩
  have hkr := (Submodule.equivMapOfInjective E.subtype Subtype.val_injective f.ker).finrank_eq
  rw [he,planeOutput_ker_finrank_three a b hli hp hs] at hkr
  have hfr : f.range=exteriorProjection T G a b := by
    rw [←exteriorW_map_planeOutput]
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [hfr,hD,hkr] at hdim
  exact hdim.symm

#print axioms exteriorW_map_planeOutput
#print axioms exteriorW_finrank_six
#print axioms outside_beta_injective
#print axioms outside_beta_rank
#print axioms exterior_native_mem
#print axioms outerRight_range_finrank
#print axioms exterior_rowBank
#print axioms planeOutput_surjective
#print axioms planeOutput_ker_finrank_three
#print axioms rowBank_le_planeOutput_ker
#print axioms planeOutput_ker_eq_rowBank
end M3SharpPlane
