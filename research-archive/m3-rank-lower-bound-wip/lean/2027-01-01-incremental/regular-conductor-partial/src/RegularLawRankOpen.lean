import RegularLiteralPairDependence
import RegularCrossAxesSource
/-! Simultaneous fixed rank specialization modulo one fixed line. The line
may vary with a *finite* parameter, but each choice is literal and constant
before eta is chosen. We express transport intrinsically using relations. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I J:Type*} [Field K] [Fintype I] [Fintype J]

def PairLineRelation (x y t:I→K) : Prop:=
  ∃ c:Fin 2→K,c≠0∧c 0•x+c 1•y∈K∙t

theorem pairLineRelation_iff_quotient_dependent (x y t:I→K) :
    PairLineRelation x y t↔¬LinearIndependent K ![(K∙t).mkQ x,(K∙t).mkQ y]:=by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · rintro ⟨c,hc,hm⟩ h
    apply hc
    funext j
    apply h c _ j
    rw [Fin.sum_univ_two]
    change c 0•(K∙t).mkQ x+c 1•(K∙t).mkQ y=0
    rw [←map_smul,←map_smul,←map_add]
    exact (LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ]))
  · intro hn
    push_neg at hn
    obtain ⟨c,he,j,hj⟩:=hn
    refine ⟨c,fun hz=>hj (by rw [hz];rfl),?_⟩
    rw [Fin.sum_univ_two] at he
    change c 0•(K∙t).mkQ x+c 1•(K∙t).mkQ y=0 at he
    rw [←map_smul,←map_smul,←map_add] at he
    have hh:c 0•x+c 1•y∈(K∙t).mkQ.ker:=he
    rwa [Submodule.ker_mkQ] at hh

-- A finite rank-open simultaneously preserves zero membership for each
-- column separately, and dependence of a pair modulo the fixed line.
def PairQuotientGeneric (eta:Fin 3→K) (P Q:(Fin 3→K)→ₗ[K](I→K)) (t:I→K):Prop:=
  (P eta∈K∙t→∀ x,P x∈K∙t)∧(Q eta∈K∙t→∀ x,Q x∈K∙t)∧
  (PairLineRelation (P eta) (Q eta) t→∀ x,PairLineRelation (P x) (Q x) t)

theorem nColumnMap_one_inj_iff {V:Type*} [AddCommGroup V] [Module K V]
    (P:(Fin 3→K)→ₗ[K]V) (eta:Fin 3→K):
    Function.Injective (nColumnMap (fun _:Fin 1=>P) eta)↔P eta≠0:=by
  constructor
  · intro hi hz
    have he: nColumnMap (fun _:Fin 1=>P) eta ![1]=nColumnMap (fun _:Fin 1=>P) eta 0:=by simp [nColumnMap,hz]
    have hh:=congrFun (hi he) 0
    simp at hh
  · intro hn u v he
    change (∑ j:Fin 1,u j•P eta)=(∑ j:Fin 1,v j•P eta) at he
    simp only [Fin.sum_univ_one] at he
    funext j
    fin_cases j
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,he,sub_self] : (u 0-v 0)•P eta=0)).resolve_right hn)

theorem nColumnMap_two_not_injective_iff (P Q:(Fin 3→K)→ₗ[K](I→K)) (t:I→K) (eta:Fin 3→K):
    ¬Function.Injective (nColumnMap ![(lineShadow t).comp P,(lineShadow t).comp Q] eta)↔PairLineRelation (P eta) (Q eta) t:=by
  classical
  let F:=nColumnMap ![(lineShadow t).comp P,(lineShadow t).comp Q] eta
  have hF (c:Fin 2→K):F c=lineShadow t (c 0•P eta+c 1•Q eta):=by
    simp [F,nColumnMap,Fin.sum_univ_two,map_add,map_smul]
  constructor
  · intro h
    have hn:F.ker≠⊥:=fun he=>h (LinearMap.ker_eq_bot.mp he)
    obtain ⟨c,hc,hc0⟩:=(Submodule.ne_bot_iff _).mp hn
    refine ⟨c,hc0,?_⟩
    have he:=LinearMap.mem_ker.mp hc
    rw [hF] at he
    rwa [←lineShadow_ker t]
  · rintro ⟨c,hc,hm⟩ h
    apply hc
    apply h
    rw [map_zero]
    rw [←lineShadow_ker t] at hm
    exact (hF c).trans (LinearMap.mem_ker.mp hm)

theorem pairQuotient_open_family (P Q:J→(Fin 3→K)→ₗ[K](I→K)) (t:J→I→K):
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→∀ j,PairQuotientGeneric eta (P j) (Q j) (t j):=by
  classical
  let FP:J→Fin 1→(Fin 3→K)→ₗ[K]((I→K)×(I×I→K)):=fun j _=>(lineShadow (t j)).comp (P j)
  let FQ:J→Fin 1→(Fin 3→K)→ₗ[K]((I→K)×(I×I→K)):=fun j _=>(lineShadow (t j)).comp (Q j)
  let F:J→Fin 2→(Fin 3→K)→ₗ[K]((I→K)×(I×I→K)):=fun j=>![(lineShadow (t j)).comp (P j),(lineShadow (t j)).comp (Q j)]
  obtain ⟨p,hp,hpg⟩:=finite_nColumn_rank_open FP
  obtain ⟨q,hq,hqg⟩:=finite_nColumn_rank_open FQ
  obtain ⟨r,hr,hrg⟩:=finite_nColumn_rank_open F
  refine ⟨p*q*r,mul_ne_zero (mul_ne_zero hp hq) hr,fun eta he j=>⟨?_,?_,?_⟩⟩
  · intro hz x
    rw [←lineShadow_ker (t j)] at hz ⊢
    apply LinearMap.mem_ker.mpr
    by_contra hn
    have hi:=hpg eta (by rw [map_mul,map_mul] at he;exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp he).1).1) j x ((nColumnMap_one_inj_iff _ _).mpr hn)
    exact ((nColumnMap_one_inj_iff _ _).mp hi) (LinearMap.mem_ker.mp hz)
  · intro hz x
    rw [←lineShadow_ker (t j)] at hz ⊢
    apply LinearMap.mem_ker.mpr
    by_contra hn
    have hi:=hqg eta (by rw [map_mul,map_mul] at he;exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp he).1).2) j x ((nColumnMap_one_inj_iff _ _).mpr hn)
    exact ((nColumnMap_one_inj_iff _ _).mp hi) (LinearMap.mem_ker.mp hz)
  · intro hz x
    by_contra hn
    apply (nColumnMap_two_not_injective_iff _ _ _ _).mpr hz
    exact hrg eta (by rw [map_mul] at he;exact (mul_ne_zero_iff.mp he).2) j x (not_not.mp (fun h=>hn ((nColumnMap_two_not_injective_iff _ _ _ _).mp h)))

#print axioms pairLineRelation_iff_quotient_dependent
#print axioms pairQuotient_open_family
end M3Atoms
