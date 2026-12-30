import NormalStationarySaving
import MMRank.CoordinateComponents
import MMRank.ConductorSupportInjection
/-! Decompose a stationary restricted conductor into literal joint-mask
classes. Each nonzero class has one physical test word and at most three
active labels, via original physical capacities. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [Infinite K]

noncomputable def maskClassSet (p:I→(Fin 3→K)→ₗ[K]K) (f:(Fin 3→K)→ₗ[K]K):Set I:=
  {i|p i=f}

set_option backward.isDefEq.respectTransparency false in
theorem normal_stationary_class_one
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (hrect:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r))
    (hγ:Function.Injective T.gammaLin)
    (eta u₀:Fin 3→K) (heta0:eta≠0) (heta:Disjoint N (normalColumnBank eta))
    (h1:∀ i,T.maskLin eta u₀ i=1) (hgen:MMRank.MatrixDirectionGeneric T.U eta)
    (hcapU:∀ a:Fin 3→K,a≠0→∀ G:Finset I,(∀ i∈G,T.U i∈normalColumnBank a)→G.card≤3)
    (hcapV:∀ G:Finset I,∀ R:Submodule K (Fin 3→K),Module.finrank K R≤2→N≤rowOnlyBank (P:=Fin 3) R→
      (∀ i∈G,T.V i∈rowOnlyBank (P:=Fin 3) R)→G.card≤2)
    (f:(Fin 3→K)→ₗ[K]K)
    (S:Submodule K (I→K))
    (hSdef:S=MMRank.coordinateSection K (T.conductorD eta) (maskClassSet (T.maskForm eta) f))
    (hS:S≠⊥) :
    ∃ (d:I→K) (a r:Fin 3→K) (G:Finset I),
      d∈S∧d≠0∧a≠0∧r≠0∧S=K∙d∧
      T.gamma (Matrix.vecMulVec a r)=d∧G=(by classical exact Finset.univ.filter (fun i=>d i≠0))∧G.card≤3∧
      ∀ i∈G,T.maskForm eta i=f∧(T.U i).rank≤1 := by
  classical
  subst S
  let S:=MMRank.coordinateSection K (T.conductorD eta) (maskClassSet (T.maskForm eta) f)
  have hsection (d:I→K)(hd:d∈S): d∈T.conductorD eta∧∀ i,d i≠0→T.maskForm eta i=f:=by
    change d∈MMRank.coordinateSection K (T.conductorD eta) (maskClassSet (T.maskForm eta) f) at hd
    refine ⟨(MMRank.mem_coordinateSection.mp hd).1,?_⟩
    intro i hi
    by_contra hn
    exact hi ((MMRank.mem_coordinateSection.mp hd).2 i (show i∉maskClassSet (T.maskForm eta) f from hn))
  obtain ⟨d,hd,hds⟩:=MMRank.exists_mem_support_eq S
  have hd0:d≠0:=by
    obtain ⟨d',hd',hd'0⟩:=S.ne_bot_iff.mp hS
    obtain ⟨i,hi⟩:=exists_nonzero_coord hd'0
    intro hz
    exact (hds i).mpr ⟨d',hd',hi⟩ (congrFun hz i)
  obtain ⟨i,hi⟩:=exists_nonzero_coord hd0
  let G:=Finset.univ.filter (fun j=>d j≠0)
  let a:=(T.U i).mulVec eta
  have ha:a≠0:=by
    intro hz
    have hh:=h1 i
    rw [T.maskLin_dot] at hh
    change dotProduct u₀ a=1 at hh
    rw [hz,dotProduct_zero] at hh
    exact zero_ne_one hh
  have hdf:T.maskForm eta i=f:=(hsection d hd).2 i hi
  have hclass (d':I→K) (hd':d'∈S) (j:I) (hj:d' j≠0):T.maskForm eta j=T.maskForm eta i:=
    ((hsection d' hd').2 j hj).trans hdf.symm
  obtain ⟨r,hr,hrep⟩:=h.normal_stationary_rep_outer_disjoint hγ eta heta0 heta u₀ h1 d
    (hsection d hd).1 i hi (fun j hj u=>LinearMap.congr_fun (hclass d hd j hj) u)
  have hGclass(j:I) (hj:j∈G):T.maskForm eta j=f:=(hclass d hd j (Finset.mem_filter.mp hj).2).trans hdf
  have heval:∀ j∈G,(T.U j).mulVec eta=a:=by
    intro j hj
    funext p
    have hh:=LinearMap.congr_fun (hclass d hd j (Finset.mem_filter.mp hj).2) (Pi.single p (1:K))
    change T.maskLin eta (Pi.single p 1) j=T.maskLin eta (Pi.single p 1) i at hh
    rw [T.maskLin_dot,T.maskLin_dot,single_dotProduct,single_dotProduct,one_mul,one_mul] at hh
    exact hh
  have hGz:∀ j∉G,T.gamma (Matrix.vecMulVec a r) j=0:=by
    intro j hj
    rw [hrep]
    by_contra hz
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  have hLow:=normal_stationary_support_low h hN hrect eta a r ha hr _ rfl G hGz heval hgen
  have hUcol(j:I) (hj:j∈G):T.U j∈normalColumnBank a:=by
    obtain ⟨b,hb⟩:=normal_low_eval_column (T.U j) eta a ha (hLow j hj) (heval j hj)
    rw [hb]
    exact ⟨b,rfl⟩
  have hGc:=hcapU a ha G hUcol
  let E:=S.comap T.gammaLin
  have hEs:supported T G E:=by
    intro C hC j hj
    by_contra hn
    have hh:∃ v∈S,v j≠0:=⟨T.gamma C,hC,hn⟩
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hds j).mpr hh⟩)
  have hEcol(C:Matrix (Fin 3) (Fin 3) K) (hC:C∈E):∃ b:Fin 3→K,C=Matrix.vecMulVec a b:=by
    by_cases hz:T.gamma C=0
    · have hC0:C=0:=hγ (hz.trans (map_zero T.gammaLin).symm)
      exact ⟨0,hC0.trans (Matrix.vecMulVec_zero a).symm⟩
    · obtain ⟨j,hj⟩:=exists_nonzero_coord hz
      have hjG:j∈G:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hds j).mpr ⟨T.gamma C,hC,hj⟩⟩
      obtain ⟨b,hb,hrep'⟩:=h.normal_stationary_rep_outer_disjoint hγ eta heta0 heta u₀ h1
        (T.gamma C) (hsection (T.gamma C) hC).1 j hj
        (fun k hk u=>LinearMap.congr_fun ((hclass _ hC k hk).trans (hclass _ hC j hj).symm) u)
      refine ⟨b,hγ ?_⟩
      rw [← heval j hjG]
      exact hrep'.symm
  have hE1:=stationary_group_dim_one h hN G hGc E hEs a ha hEcol (hcapV G)
  have hSle:S≤T.gammaLin.range:=by
    intro w hw
    have hh: w∈T.conductorD eta:=(hsection w hw).1
    have hOne:1∈T.maskSpace eta:=⟨u₀,funext h1⟩
    have he:=hh 1 hOne
    obtain ⟨C,hC⟩:=he
    exact ⟨C,by simpa using hC⟩
  have heq:E.map T.gammaLin=S:=Submodule.map_comap_eq_self hSle
  have hdE:Module.finrank K E=Module.finrank K S:=by
    rw [← heq]
    exact (Submodule.equivMapOfInjective T.gammaLin hγ E).finrank_eq
  have hS1:Module.finrank K S≤1:=by omega
  have hline:K∙d=S:=by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hd)
    rw [finrank_span_singleton hd0]
    exact hS1
  exact ⟨d,a,r,G,hd,hd0,ha,hr,hline.symm,hrep,rfl,hGc,fun j hj=>⟨hGclass j hj,hLow j hj⟩⟩

#print axioms normal_stationary_class_one
end M3Foundation
