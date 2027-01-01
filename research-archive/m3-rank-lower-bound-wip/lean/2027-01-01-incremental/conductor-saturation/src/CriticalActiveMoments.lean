import CriticalSecondData
import SupportRankBudget
import ResponseRelationCancellation
import ConductorReduction
import VandermondeMoments
/-! Critical affine groups have at most three labels under the generic
point-capacity witness. At least fourteen active labels therefore give
five distinct nodes and five independent active square moments. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]
namespace CriticalSecondData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

theorem mask_same_node (S:CriticalSecondData T eta) (i j:I)
    (hi:¬secondInactive T eta i) (hj:¬secondInactive T eta j) (ht:S.t i=S.t j)
    (u:Fin 3→K) :
    T.maskLin eta u i=(S.rho i/S.rho j)*T.maskLin eta u j := by
  obtain ⟨a,b,c,rfl⟩:=S.uspan u
  obtain ⟨hi1,hi2⟩:=S.affine_coords i hi
  obtain ⟨hj1,hj2⟩:=S.affine_coords j hj
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hi1,hi2,hj1,hj2,ht]
  change a*S.rho i+b*(S.rho i*S.t j)+c*(S.rho i*S.t j^2)=
    (S.rho i/S.rho j)*(a*S.rho j+b*(S.rho j*S.t j)+c*(S.rho j*S.t j^2))
  field_simp [S.rho_nonzero j hj] <;> ring

theorem node_group_capacity (S:CriticalSecondData T eta) (hcap:EvalPointCapacity T eta)
    (G:Finset I) (t0:K) (hG:∀ i∈G,¬secondInactive T eta i∧S.t i=t0) :
    G.card≤3:=by
  classical
  by_cases hn:G=∅
  · simp [hn]
  obtain ⟨j,hj⟩:=Finset.nonempty_iff_ne_empty.mpr hn
  have hj0:(T.U j).mulVec eta≠0:=by
    intro hz
    have hh:=S.rho_nonzero j (hG j hj).1
    change T.maskLin eta S.u0 j≠0 at hh
    exact hh (by rw [T.maskLin_dot,hz,dotProduct_zero])
  apply hcap ((T.U j).mulVec eta) hj0 G
  intro i hi
  refine Submodule.mem_span_singleton.mpr ⟨S.rho i/S.rho j,?_⟩
  funext p
  have hh:=S.mask_same_node i j (hG i hi).1 (hG j hj).1 ((hG i hi).2.trans (hG j hj).2.symm) (Pi.single p (1:K))
  simp only [T.maskLin_dot,single_one_dotProduct] at hh
  exact hh.symm

noncomputable def active (_ : CriticalSecondData T eta) : Finset I:=activeLabels T eta

theorem active_nodes_card_ge_five (S:CriticalSecondData T eta) (hcap:EvalPointCapacity T eta)
    (hact:14≤S.active.card) : 5≤(S.active.image S.t).card := by
  classical
  have hh:=Finset.card_eq_sum_card_image S.t S.active
  have hcount:S.active.card≤3*(S.active.image S.t).card:=by
    calc
      _=∑ b∈S.active.image S.t,(S.active.filter (fun i=>S.t i=b)).card:=hh
      _≤∑ b∈S.active.image S.t,3:=by
        apply Finset.sum_le_sum
        intro b hb
        apply S.node_group_capacity hcap _ b
        intro i hi
        obtain ⟨hia,hib⟩:=Finset.mem_filter.mp hi
        exact ⟨(Finset.mem_filter.mp hia).2,hib⟩
      _=3*(S.active.image S.t).card:=by simp [mul_comm]
  omega

noncomputable def squareMoment (S:CriticalSecondData T eta) (k:Fin 5):I→K:=
  ![(T.maskLin eta S.u0)*(T.maskLin eta S.u0),
    (T.maskLin eta S.u0)*(T.maskLin eta S.u1),
    (T.maskLin eta S.u0)*(T.maskLin eta S.u2),
    (T.maskLin eta S.u1)*(T.maskLin eta S.u2),
    (T.maskLin eta S.u2)*(T.maskLin eta S.u2)] k

theorem squareMoment_mem (S:CriticalSecondData T eta) (k:Fin 5):
    S.squareMoment k∈productSpan (T.maskSpace eta) (T.maskSpace eta):=by
  fin_cases k <;> exact mul_mem_productSpan ⟨_,rfl⟩ ⟨_,rfl⟩

theorem squareMoment_eval (S:CriticalSecondData T eta) (k:Fin 5) (i:I)
    (hi:¬secondInactive T eta i):
    S.squareMoment k i=(S.rho i)^2*(S.t i)^k.val:=by
  obtain ⟨h1,h2⟩:=S.affine_coords i hi
  fin_cases k <;> simp [squareMoment,Pi.mul_apply,h1,h2,rho] <;> ring

theorem squareMoment_active_rank (S:CriticalSecondData T eta)
    (hcap:EvalPointCapacity T eta) (hact:14≤S.active.card) :
    5≤Module.finrank K ((productSpan (T.maskSpace eta) (T.maskSpace eta)).map (supportRestrict (K:=K) S.active)) := by
  classical
  let G:=S.active
  let f:=supportRestrict (K:=K) G
  have hn:=S.active_nodes_card_ge_five hcap hact
  obtain ⟨D,hD,hDc⟩:=Finset.exists_subset_card_eq hn
  let e:Fin 5≃{t//t∈D}:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hDc])
  let node:Fin 5→K:=fun j=>(e j).val
  have hnode:Function.Injective node:=fun j k he=>e.injective (Subtype.ext he)
  have hlabel (j:Fin 5):∃ i∈G,S.t i=node j:=by
    have hh:node j∈S.active.image S.t:=hD (e j).property
    obtain ⟨i,hi,hie⟩:=Finset.mem_image.mp hh
    exact ⟨i,hi,hie⟩
  choose i hi he using hlabel
  let w (k:Fin 5):({i//i∈G}→K):=f (S.squareMoment k)
  have hLI:LinearIndependent K w:=by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc k
    have hh (j:Fin 5):∑ k:Fin 5,c k*(node j)^k.val=0:=by
      have heq:=congrFun hc ⟨i j,hi j⟩
      change (∑ k:Fin 5,c k•w k) ⟨i j,hi j⟩=0 at heq
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at heq
      have hw (k:Fin 5):w k ⟨i j,hi j⟩=(S.rho (i j))^2*(node j)^k.val:=by
        change S.squareMoment k (i j)=_
        rw [S.squareMoment_eval k _ (Finset.mem_filter.mp (hi j)).2,he j]
      simp_rw [hw] at heq
      have hw0: (S.rho (i j))^2≠0:=pow_ne_zero _ (S.rho_nonzero _ (Finset.mem_filter.mp (hi j)).2)
      apply mul_left_cancel₀ hw0
      rw [mul_zero,Finset.mul_sum]
      convert heq using 1
      apply Finset.sum_congr rfl
      intro r hr
      ring
    exact congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hnode hh) k
  have hle:Submodule.span K (Set.range w)≤(productSpan (T.maskSpace eta) (T.maskSpace eta)).map f:=by
    apply Submodule.span_le.mpr
    rintro x ⟨k,rfl⟩
    exact ⟨S.squareMoment k,S.squareMoment_mem k,rfl⟩
  have hd:=Submodule.finrank_mono hle
  rw [finrank_span_eq_card hLI,Fintype.card_fin] at hd
  exact hd

#print axioms CriticalSecondData.node_group_capacity
#print axioms CriticalSecondData.squareMoment_active_rank
end CriticalSecondData
end M3Foundation
