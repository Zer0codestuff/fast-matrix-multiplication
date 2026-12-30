import NormalRankOneSpace
import NormalMatchingChart
import NormalStationarySaving
import AlternatingPairMatching
/-! A mixed compression with full physical row aggregate contains two
common-row normals.  The third normal is injective on the annihilator
of that row; a prescribed generic polynomial then supplies the matching
response chart. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

noncomputable def normalLinearPolynomial (w:Fin 3→K):MvPolynomial (Fin 3) K:=
  ∑ j,MvPolynomial.C (w j)*MvPolynomial.X j

theorem normalLinearPolynomial_eval (w eta:Fin 3→K):
    MvPolynomial.eval eta (normalLinearPolynomial w)=dotProduct w eta:=by simp [normalLinearPolynomial,dotProduct]

theorem normalLinearPolynomial_nonzero (w:Fin 3→K) (hw:w≠0):normalLinearPolynomial w≠0:=by
  obtain ⟨i,hi⟩:=exists_nonzero_coord hw
  intro he
  have hh:=congrArg (MvPolynomial.eval (Pi.single i (1:K))) he
  rw [normalLinearPolynomial_eval,map_zero,dotProduct_single,mul_one] at hh
  exact hi hh

theorem rowBank_matrix_outer (r:Fin 3→K) (hr:r≠0) (A:Matrix (Fin 3) (Fin 3) K)
    (h:A∈rowOnlyBank (P:=Fin 3) (K∙r)):∃ t:Fin 3→K,A=Matrix.vecMulVec t r := by
  obtain ⟨q,hq⟩:=exists_nonzero_coord hr
  let t:Fin 3→K:=fun p=>A p q/r q
  refine ⟨t,?_⟩
  ext p j
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (h p)
  have h0:=congrFun hc q
  have h1:=congrFun hc j
  change c*r q=A p q at h0
  change c*r j=A p j at h1
  change A p j=(A p q/r q)*r j
  rw [← h0,mul_div_cancel_right₀ _ hq,h1]

theorem mixed_no_common_right_kernel (N:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hFull:¬∃ R:Submodule K (Fin 3→K),Module.finrank K R=2∧N≤rowOnlyBank (P:=Fin 3) R)
    (v:Fin 3→K) (hv:v≠0):∃ A∈N,A.mulVec v≠0 := by
  by_contra! h
  apply hFull
  refine ⟨(dotLin v).ker,normal_perp_dim_two v hv,?_⟩
  intro A hA i
  apply LinearMap.mem_ker.mpr
  have hh:=congrFun (h A hA) i
  change dotProduct (fun j=>A i j) v=0 at hh
  change dotProduct v (fun j=>A i j)=0
  simpa only [dotProduct_comm] using hh

structure MixedNormalData (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) where
  B:Module.Basis (Fin 3) K N
  r:Fin 3→K
  t:Fin 2→Fin 3→K
  r0:r≠0
  tLI:LinearIndependent K t
  B0:(B 0).val=Matrix.vecMulVec (t 0) r
  B1:(B 1).val=Matrix.vecMulVec (t 1) r
  a:Fin 2→Fin 3→K
  aLI:LinearIndependent K a
  a_ann:∀ j,dotProduct r (a j)=0
  imageLI:LinearIndependent K (fun j=>(B 2).val.mulVec (a j))

set_option backward.isDefEq.respectTransparency false in
theorem normal_mixed_data
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (hFull:¬∃ R:Submodule K (Fin 3→K),Module.finrank K R=2∧N≤rowOnlyBank (P:=Fin 3) R)
    (r:Fin 3→K) (r0:r≠0) (x y:N)
    (hxy:LinearIndependent K (![x,y]:Fin 2→N))
    (hx:x.val∈rowOnlyBank (P:=Fin 3) (K∙r)) (hy:y.val∈rowOnlyBank (P:=Fin 3) (K∙r)):
    Nonempty (MixedNormalData N) := by
  obtain ⟨t0,ht0⟩:=rowBank_matrix_outer r r0 x.val hx
  obtain ⟨t1,ht1⟩:=rowBank_matrix_outer r r0 y.val hy
  let t:Fin 2→Fin 3→K:=![t0,t1]
  have hT:LinearIndependent K t:=by
    apply Fintype.linearIndependent_iff.mpr
    intro c he j
    have hz:∑ i:Fin 2,c i • (![x,y]:Fin 2→N) i=0:=by
      apply Subtype.ext
      change N.subtype (∑ i:Fin 2,c i • (![x,y]:Fin 2→N) i)=0
      rw [map_sum];simp only [map_smul]
      ext p q
      have hh:=congrFun he p
      simp only [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul,t,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,Pi.zero_apply] at hh
      change c 0*t0 p+c 1*t1 p=0 at hh
      simp [Fin.sum_univ_two,ht0,ht1,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul]
      linear_combination r q * hh
    exact Fintype.linearIndependent_iff.mp hxy _ hz j
  let S:=Submodule.span K (Set.range (![x,y]:Fin 2→N))
  have hS:Module.finrank K S=2:=by rw [finrank_span_eq_card hxy,Fintype.card_fin]
  have hSt:S≠⊤:=by intro he;rw [he,finrank_top,hN] at hS;omega
  obtain ⟨z,_,hz⟩:=Set.not_subset.mp (show ¬(⊤:Submodule K N)≤S from fun he=>hSt (top_le_iff.mp he))
  have hLI:LinearIndependent K (![x,y,z]:Fin 3→N):=by
    apply Fintype.linearIndependent_iff.mpr
    intro c he j
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons] at he
    change c 0 • x+c 1 • y+c 2 • z=0 at he
    have hc:c 2=0:=by
      by_contra hn
      have hm:c 0 • x+c 1 • y∈S:=S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨0,rfl⟩)) (S.smul_mem _ (Submodule.subset_span ⟨1,rfl⟩))
      have hz':c 2 • z∈S:=by
        have hneg:c 2 • z= -(c 0 • x+c 1 • y):=eq_neg_iff_add_eq_zero.mpr (by rw [add_comm];exact he)
        rw [hneg];exact S.neg_mem hm
      have hh:=S.smul_mem (c 2)⁻¹ hz'
      rw [smul_smul,inv_mul_cancel₀ hn,one_smul] at hh
      exact hz hh
    rw [hc,zero_smul,add_zero] at he
    have hh:∑ i:Fin 2,(![c 0,c 1]:Fin 2→K) i • (![x,y]:Fin 2→N) i=0:=by simpa [Fin.sum_univ_two] using he
    have h':=Fintype.linearIndependent_iff.mp hxy _ hh
    fin_cases j <;>first | exact h' 0 | exact h' 1 | exact hc
  have hTop:Submodule.span K (Set.range (![x,y,z]:Fin 3→N))=⊤:=Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hLI,Fintype.card_fin,hN])
  let B:=Module.Basis.mk hLI (by rw [hTop])
  have hB (j:Fin 3):B j=(![x,y,z]:Fin 3→N) j:=by simp [B]
  have hB0:(B 0).val=Matrix.vecMulVec (t 0) r:=by rw [hB];exact ht0
  have hB1:(B 1).val=Matrix.vecMulVec (t 1) r:=by rw [hB];exact ht1
  let H:Submodule K (Fin 3→K):=(dotLin r).ker
  let C:=Module.finBasisOfFinrankEq K H (normal_perp_dim_two r r0)
  let a:Fin 2→Fin 3→K:=fun j=>(C j).val
  have ha:LinearIndependent K a:=C.linearIndependent.map' H.subtype (LinearMap.ker_eq_bot.mpr H.subtype_injective)
  have ha_ann(j:Fin 2):dotProduct r (a j)=0:=LinearMap.mem_ker.mp (C j).property
  let F:H→ₗ[K](Fin 3→K):=(B 2).val.mulVecLin.comp H.subtype
  have hF:Function.Injective F:=by
    intro u v he
    apply Subtype.ext
    by_contra hn
    have hk:∃ A∈N,A.mulVec (u.val-v.val)≠0:=mixed_no_common_right_kernel N hFull _ (sub_ne_zero.mpr hn)
    obtain ⟨A,hA,hA0⟩:=hk
    apply hA0
    let X:N:=⟨A,hA⟩
    have heq:A=∑ j:Fin 3,B.repr X j • (B j).val:=by
      have hh:=congrArg N.subtype (B.sum_repr X)
      rw [map_sum] at hh
      simp only [map_smul,Submodule.subtype_apply] at hh
      exact hh.symm
    have hs:dotProduct r (u.val-v.val)=0:=by
      have hu:=LinearMap.mem_ker.mp u.property
      have hv:=LinearMap.mem_ker.mp v.property
      change dotProduct r u.val=0 at hu
      change dotProduct r v.val=0 at hv
      rw [dotProduct_sub,hu,hv,sub_zero]
    have hlast:(B 2).val.mulVec (u.val-v.val)=0:=by rw [Matrix.mulVec_sub];exact sub_eq_zero.mpr he
    rw [heq,Matrix.sum_mulVec,Fin.sum_univ_three]
    simp [Matrix.smul_mulVec,hB0,hB1,Matrix.vecMulVec_mulVec,hs,hlast]
  have hImg:LinearIndependent K (fun j=>(B 2).val.mulVec (a j)):=C.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hF)
  exact ⟨⟨B,r,t,r0,hT,hB0,hB1,a,ha,ha_ann,hImg⟩⟩

theorem MixedNormalData.no_saving
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (M:MixedNormalData N)
    (hFull:¬∃ R:Submodule K (Fin 3→K),Module.finrank K R=2∧N≤rowOnlyBank (P:=Fin 3) R)
    (t r:Fin 3→K) (ht:t≠0) (hr:r≠0):N⊓stationaryRowBank r≠K∙(Matrix.vecMulVec t r) := by
  intro he
  have hT:Matrix.vecMulVec t r∈N:=(show Matrix.vecMulVec t r∈N⊓stationaryRowBank r by rw [he];exact Submodule.mem_span_singleton_self _).1
  let X:N:=⟨Matrix.vecMulVec t r,hT⟩
  have hsum:∑ j:Fin 3,M.B.repr X j • (M.B j).val=Matrix.vecMulVec t r:=by
    have hh:=congrArg N.subtype (M.B.sum_repr X)
    rw [map_sum] at hh
    simp only [map_smul,Submodule.subtype_apply] at hh
    exact hh
  have hX(j:Fin 2):M.B.repr X 2 • ((M.B 2).val.mulVec (M.a j))=dotProduct r (M.a j) • t:=by
    have hh:=congrArg (fun A:Matrix (Fin 3) (Fin 3) K=>A.mulVec (M.a j)) hsum
    rw [Matrix.sum_mulVec,Fin.sum_univ_three] at hh
    simpa [Matrix.smul_mulVec,M.B0,M.B1,Matrix.vecMulVec_mulVec,op_smul_eq_smul,M.a_ann] using hh
  have hc:M.B.repr X 2=0:=by
    by_contra hn
    have h0:=hX 0
    have h1:=hX 1
    have hLI:=M.imageLI.units_smul (fun _:Fin 2=>Units.mk0 _ hn)
    have he':LinearIndependent K (![dotProduct r (M.a 0) • t,dotProduct r (M.a 1) • t]:Fin 2→Fin 3→K):=by
      convert hLI using 1
      funext j;fin_cases j <;>first | exact h0.symm | exact h1.symm
    have hle:Submodule.span K (Set.range (![dotProduct r (M.a 0) • t,dotProduct r (M.a 1) • t]:Fin 2→Fin 3→K))≤K∙t:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      fin_cases j <;>exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hh:=Submodule.finrank_mono hle
    rw [finrank_span_eq_card he',Fintype.card_fin,finrank_span_singleton ht] at hh
    omega
  have houter:Matrix.vecMulVec t r∈stationaryRowBank M.r:=by
    rw [← hsum,Fin.sum_univ_three,hc,zero_smul,add_zero,M.B0,M.B1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (fun p=>Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.smul_mem _ _ (fun p=>Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  obtain ⟨i,hi⟩:=exists_nonzero_coord ht
  have hrow:t i • r∈K∙M.r:=houter i
  have hh:K∙r≤K∙M.r:=by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    have hm:=(K∙M.r).smul_mem (t i)⁻¹ hrow
    rwa [smul_smul,inv_mul_cancel₀ hi,one_smul] at hm
  have heq:K∙r=K∙M.r:=Submodule.eq_of_le_of_finrank_le hh (by rw [finrank_span_singleton hr,finrank_span_singleton M.r0])
  have hM0:(M.B 0).val∈N⊓stationaryRowBank r:=by
    refine ⟨(M.B 0).property,?_⟩
    rw [stationaryRowBank,heq,M.B0]
    exact fun i=>Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hM1:(M.B 1).val∈N⊓stationaryRowBank r:=by
    refine ⟨(M.B 1).property,?_⟩
    rw [stationaryRowBank,heq,M.B1]
    exact fun i=>Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [he] at hM0 hM1
  obtain ⟨c0,hc0⟩:=Submodule.mem_span_singleton.mp hM0
  obtain ⟨c1,hc1⟩:=Submodule.mem_span_singleton.mp hM1
  have h1:c1≠0:=by
    intro hz
    rw [hz,zero_smul] at hc1
    exact M.B.ne_zero 1 (Subtype.ext hc1.symm)
  have hsum:∑ j:Fin 3,(![c1,-c0,0]:Fin 3→K) j • M.B j=0:=by
    apply Subtype.ext
    change N.subtype (∑ j:Fin 3,(![c1,-c0,0]:Fin 3→K) j • M.B j)=0
    rw [map_sum]
    simp only [map_smul,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,zero_smul,add_zero,Submodule.subtype_apply]
    change c1 • (M.B 0).val+(-c0) • (M.B 1).val+0 • (M.B 2).val=0
    rw [← hc0,← hc1,smul_smul,smul_smul,neg_mul,mul_comm c1 c0,neg_smul,add_neg_cancel,zero_smul,add_zero]
  exact h1 (Fintype.linearIndependent_iff.mp M.B.linearIndependent _ hsum 0)

#print axioms normal_mixed_data
#print axioms MixedNormalData.no_saving
end M3Foundation
