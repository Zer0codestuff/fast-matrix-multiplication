import RankTwoCrossGraphSpace
/-! One-dimensional nonzero cross banks force a common compression
without choosing a coordinate gauge: c0 A b0=0 identically. -/
namespace M3Native
open scoped BigOperators Matrix
open M3Foundation M3Conductor M3Pointcap
variable {K:Type*} [Field K] [Infinite K]

def rankTwoTop (M:Matrix (Fin 3) (Fin 3) K):Matrix (Fin 2) (Fin 2) K:=
  fun i j=>M i.castSucc j.castSucc

def rankTwoExtend (b:Fin 2→K):Fin 3→K:=![b 0,b 1,0]

theorem rankTwo_det_block (M:Matrix (Fin 3) (Fin 3) K) (h22:M 2 2=0):
    M.det=dotProduct (rankTwoC M) ((rankTwoTop M).mulVec (rankTwoB M))-
      (M 0 0+M 1 1)*rankTwoQ M := by
  simp [Matrix.det_fin_three,h22,rankTwoC,rankTwoTop,rankTwoB,rankTwoQ,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

def rankTwoBScalar (b:Fin 2→K) (i:Fin 2):Matrix (Fin 3) (Fin 3) K→ₗ[K]K:=
  (b i)⁻¹ • (LinearMap.proj i).comp rankTwoB

def rankTwoCScalar (b:Fin 2→K) (i:Fin 2):Matrix (Fin 3) (Fin 3) K→ₗ[K]K:=
  (b i)⁻¹ • (LinearMap.proj i).comp rankTwoC

def rankTwoMixedScalar (b c:Fin 2→K):Matrix (Fin 3) (Fin 3) K→ₗ[K]K where
  toFun M:=dotProduct c ((rankTwoTop M).mulVec b)
  map_add' X Y:=by
    have h:rankTwoTop (X+Y)=rankTwoTop X+rankTwoTop Y:=rfl
    rw [h,Matrix.add_mulVec,dotProduct_add]
  map_smul' d X:=by
    have h:rankTwoTop (d • X)=d • rankTwoTop X:=rfl
    rw [h,Matrix.smul_mulVec,dotProduct_smul]
    rfl

theorem rankTwo_one_cross_compression
    (L:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hDiag:rankTwoDiag∈L)
    (hSing:∀ M∈L,M.det=0) (b c:Fin 2→K) (hb:b≠0) (hc:c≠0)
    (hB:∀ M∈L,rankTwoB M∈K∙b) (hC:∀ M∈L,rankTwoC M∈K∙c)
    (hB0:∃ M∈L,rankTwoB M=b) (hC0:∃ M∈L,rankTwoC M=c):
    ∃ (x y u:Fin 3→K),LinearIndependent K (![x,y]:Fin 2→Fin 3→K)∧u≠0∧
      ∀ M∈L,M.mulVec x∈K∙u∧M.mulVec y∈K∙u := by
  classical
  obtain ⟨i,hi⟩:=exists_nonzero_coord hb
  obtain ⟨j,hj⟩:=exists_nonzero_coord hc
  let β:L→ₗ[K]K:=(rankTwoBScalar b i).comp L.subtype
  let γ:L→ₗ[K]K:=(rankTwoCScalar c j).comp L.subtype
  have hbform(M:L):rankTwoB M.val=β M • b:=by
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp (hB M.val M.property)
    have he:β M=a:=by
      change (b i)⁻¹ *rankTwoB M.val i=a
      rw [← ha]
      change (b i)⁻¹*(a*b i)=a
      field_simp [hi]
    rw [he]
    exact ha.symm
  have hcform(M:L):rankTwoC M.val=γ M • c:=by
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp (hC M.val M.property)
    have he:γ M=a:=by
      change (c j)⁻¹*rankTwoC M.val j=a
      rw [← ha]
      change (c j)⁻¹*(a*c j)=a
      field_simp [hj]
    rw [he]
    exact ha.symm
  have hβ:β≠0:=by
    obtain ⟨M,hM,hMb⟩:=hB0
    intro he
    have hh:=hbform ⟨M,hM⟩
    rw [hMb,he,LinearMap.zero_apply,zero_smul] at hh
    exact hb hh
  have hγ:γ≠0:=by
    obtain ⟨M,hM,hMc⟩:=hC0
    intro he
    have hh:=hcform ⟨M,hM⟩
    rw [hMc,he,LinearMap.zero_apply,zero_smul] at hh
    exact hc hh
  have hβker:β.ker≠⊤:=fun he=>hβ (LinearMap.ker_eq_top.mp he)
  have hγker:γ.ker≠⊤:=fun he=>hγ (LinearMap.ker_eq_top.mp he)
  have hQ(M:L):rankTwoQ M.val=0:=(rankTwo_det_singular_line M.val (fun t=>hSing _ (L.add_mem M.property (L.smul_mem t hDiag)))).2
  have h22(M:L):M.val 2 2=0:=(rankTwo_det_singular_line M.val (fun t=>hSing _ (L.add_mem M.property (L.smul_mem t hDiag)))).1
  have hqb(M:L):dotProduct (rankTwoC M.val) (rankTwoB M.val)=rankTwoQ M.val:=by
    simp [rankTwoC,rankTwoB,rankTwoQ,dotProduct,Fin.sum_univ_two,mul_comm]
  obtain ⟨M,hM⟩:=exists_avoid_fintype (![β.ker,γ.ker]:Fin 2→Submodule K L) (by intro k;fin_cases k;exact hβker;exact hγker)
  have hβM:β M≠0:=fun he=>hM 0 (LinearMap.mem_ker.mpr he)
  have hγM:γ M≠0:=fun he=>hM 1 (LinearMap.mem_ker.mpr he)
  have hbc:dotProduct c b=0:=by
    have hh:dotProduct (rankTwoC M.val) (rankTwoB M.val)=0:=(hqb M).trans (hQ M)
    rw [hbform,hcform,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hγM)).resolve_left hβM
  let F:L→ₗ[K]K:=(rankTwoMixedScalar b c).comp L.subtype
  have hvan(M:L) (hβM:β M≠0) (hγM:γ M≠0):F M=0:=by
    have hh:=rankTwo_det_block M.val (h22 M)
    rw [hSing M.val M.property,hQ M,mul_zero,sub_zero,hbform,hcform,Matrix.mulVec_smul,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hγM)).resolve_left hβM
  have hF:F=0:=by
    by_contra hn
    have hFk:F.ker≠⊤:=fun he=>hn (LinearMap.ker_eq_top.mp he)
    obtain ⟨M,hM⟩:=exists_avoid_fintype (![β.ker,γ.ker,F.ker]:Fin 3→Submodule K L) (by intro k;fin_cases k;exact hβker;exact hγker;exact hFk)
    apply hM 2
    exact LinearMap.mem_ker.mpr (hvan M (fun he=>hM 0 (LinearMap.mem_ker.mpr he)) (fun he=>hM 1 (LinearMap.mem_ker.mpr he)))
  have hspan:K∙b=(dotLin c).ker:=by
    have hle:K∙b≤(dotLin c).ker:=(Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hbc)
    have hc':dotLin c≠0:=fun he=>hc (dotLin_injective (by simpa using he))
    have hd:=nonzeroForm_ker_finrank (dotLin c) hc'
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
    exact Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hb];omega)
  let u:=rankTwoExtend b
  have hu:u≠0:=by intro he;apply hb;funext k;fin_cases k <;> first | exact congrFun he 0 | exact congrFun he 1
  let y:Fin 3→K:=Pi.single 2 1
  have hli:LinearIndependent K (![u,y]:Fin 2→Fin 3→K):=by
    apply linearIndependent_fin2.mpr
    refine ⟨by simp [y],?_⟩
    intro a he
    apply hb
    funext k
    fin_cases k
    · have hh:=congrFun he 0;simpa [u,y,rankTwoExtend,Pi.single_apply,Pi.smul_apply] using hh.symm
    · have hh:=congrFun he 1;simpa [u,y,rankTwoExtend,Pi.single_apply,Pi.smul_apply] using hh.symm
  refine ⟨u,y,u,hli,hu,?_⟩
  intro A hA
  let M:L:=⟨A,hA⟩
  have htop:(rankTwoTop A).mulVec b∈K∙b:=by
    rw [hspan]
    apply LinearMap.mem_ker.mpr
    have hh:=LinearMap.congr_fun hF M
    exact hh
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp htop
  constructor
  · refine Submodule.mem_span_singleton.mpr ⟨a,?_⟩
    have hbot:dotProduct (rankTwoC A) b=0:=by
      change dotProduct (rankTwoC M.val) b=0
      rw [hcform,smul_dotProduct,hbc,smul_zero]
    funext k
    fin_cases k
    · have hh:=congrFun ha 0;simpa [u,rankTwoExtend,rankTwoTop,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_succ,Pi.smul_apply,smul_eq_mul] using hh
    · have hh:=congrFun ha 1;simpa [u,rankTwoExtend,rankTwoTop,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_succ,Pi.smul_apply,smul_eq_mul] using hh
    · simp [u,rankTwoExtend,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,rankTwoC] at hbot ⊢;linear_combination -hbot
  · refine Submodule.mem_span_singleton.mpr ⟨β M,?_⟩
    have hh:=hbform M
    have hA22:A 2 2=0:=h22 M
    funext k
    fin_cases k
    · have h0:=congrFun hh 0;simpa [u,y,rankTwoExtend,rankTwoB,Matrix.mulVec,dotProduct,Pi.single_apply,Pi.smul_apply,smul_eq_mul] using h0.symm
    · have h1:=congrFun hh 1;simpa [u,y,rankTwoExtend,rankTwoB,Matrix.mulVec,dotProduct,Pi.single_apply,Pi.smul_apply,smul_eq_mul] using h1.symm
    · simp [u,y,rankTwoExtend,Matrix.mulVec,dotProduct,Pi.single_apply,hA22]

#print axioms rankTwo_one_cross_compression
end M3Native
