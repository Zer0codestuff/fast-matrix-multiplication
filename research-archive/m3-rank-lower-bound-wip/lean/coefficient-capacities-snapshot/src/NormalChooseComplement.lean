import NormalTraceAdjustment
import NormalGeometry
/-! For every nonzero singleton normal, a generic eta outside its
rank-one column locus admits a rank-one complement with s eta = 0.
The two other response directions are chosen without classifying the
physical rank of the normal. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem normal_singleton_choose_complement
    (N:Matrix (Fin 3) (Fin 3) K) (hN:N≠0) (eta:Fin 3→K)
    (heta:eta∉normalRankOneColumns (K∙N)) :
    ∃ D:NormalComplement (J:=Unit) (K∙N),∃ theta theta':Fin 3→K,
      LinearIndependent K (![eta,theta]:Fin 2→Fin 3→K)∧
      dotProduct (D.s ()) eta=0∧dotProduct (D.s ()) theta=0∧
      dotProduct (D.s ()) theta'=1∧Matrix.vecMul (D.s ()) N≠0 ∧
      (D.basis ()).val=N := by
  classical
  have heta0:eta≠0:=fun he=>heta (he.symm ▸ (normalRankOneColumns (K∙N)).zero_mem)
  have hn : N∉columnBank (K∙eta) := by
    intro he
    obtain ⟨q,hq⟩:=exists_nonzero_coord heta0
    let r:Fin 3→K:=fun j=>N q j/eta q
    have hbank:N∈normalColumnBank eta := by
      refine ⟨r,?_⟩
      ext i j
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (he j)
      have hqi:=congrFun hc q
      have hii:=congrFun hc i
      change eta i*(N q j/eta q)=N i j
      change c*eta q=N q j at hqi
      change c*eta i=N i j at hii
      rw [← hqi,← hii,mul_div_cancel_right₀ _ hq]
      ring
    have hh : N∈(K∙N)⊓normalColumnBank eta:=⟨Submodule.subset_span (by simp),hbank⟩
    rw [(normalColumnBank_disjoint (K∙N) eta heta).eq_bot,Submodule.mem_bot] at hh
    exact hN hh
  have hex : ∃ j:Fin 3,(fun i=>N i j)∉K∙eta := by
    by_contra! h
    exact hn h
  obtain ⟨j,hj⟩:=hex
  obtain ⟨f,hf,hann⟩:=Submodule.exists_le_ker_of_notMem hj
  obtain ⟨s,hs⟩:=dotLin_surjective f
  have hη : dotProduct s eta=0 := by
    have hh:=LinearMap.mem_ker.mp (hann (Submodule.subset_span (Set.mem_singleton_self eta)))
    rwa [← hs] at hh
  have hNs : Matrix.vecMul s N≠0 := by
    intro h
    apply hf
    rw [← hs]
    exact congrFun h j
  have hs0:s≠0:=fun he=>hNs (by rw [he,Matrix.zero_vecMul])
  obtain ⟨k,hk⟩:=exists_nonzero_coord hNs
  let a:Fin 3→K:=Pi.single k ((Matrix.vecMul s N) k)⁻¹
  have hdual:tracePairLin (Matrix.vecMulVec a s) N=1 := by
    change traceLinearMap (Matrix.vecMulVec a s) N=1
    rw [traceNormal_outer_eval,Matrix.dotProduct_mulVec]
    change dotProduct (Matrix.vecMul s N) (Pi.single k ((Matrix.vecMul s N) k)⁻¹)=1
    rw [dotProduct_single,mul_inv_cancel₀ hk]
  let D:=singletonNormalComplement N hN a s hdual
  have hDs:D.s ()=s:=singletonNormalComplement_s N hN a s hdual
  have hDb:(D.basis ()).val=N:=by
    simp [D,singletonNormalComplement,FiniteDimensional.basisSingleton_apply]
  let H:Submodule K (Fin 3→K):=(dotLin s).ker
  have hH2:Module.finrank K H=2 := by
    have hh:=nonzeroForm_ker_finrank (dotLin s) (fun hz=>hs0 (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K H+1=3 at hh
    omega
  have hηH:eta∈H:=LinearMap.mem_ker.mpr hη
  obtain ⟨theta,hth,hli,_⟩:=pair_basis_of_nonzero H hH2 eta hηH heta0
  have hli' : LinearIndependent K (![eta,theta]:Fin 2→Fin 3→K) := by
    have hh:=hli.comp (Equiv.swap (0:Fin 2) 1) (Equiv.swap (0:Fin 2) 1).injective
    convert hh using 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨l,hl⟩:=exists_nonzero_coord hs0
  let theta':Fin 3→K:=Pi.single l (s l)⁻¹
  have htheta':dotProduct s theta'=1:=by rw [show theta'=Pi.single l (s l)⁻¹ from rfl,dotProduct_single,mul_inv_cancel₀ hl]
  refine ⟨D,theta,theta',hli',?_,?_,?_,?_,hDb⟩
  · rw [hDs]; exact hη
  · rw [hDs]; exact LinearMap.mem_ker.mp hth
  · rw [hDs]; exact htheta'
  · rw [hDs]; exact hNs

#print axioms normal_singleton_choose_complement
end M3Foundation
