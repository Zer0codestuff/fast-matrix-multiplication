import NativeRowRankThree
import MMRank.GenericMatrixDirections
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! A rank bound on any nonempty polynomial-open set of pairs of
inputs holds for all input pairs: a failing pair supplies four
independent vectors and a nonzero polynomial determinant. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module MvPolynomial
variable {K Y:Type*} [Field K] [Infinite K]
variable [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

abbrev PairInputIndex := Fin 3 ⊕ Fin 3

def firstInput (x:PairInputIndex→K):Fin 3→K:=fun j=>x (Sum.inl j)
def secondInput (x:PairInputIndex→K):Fin 3→K:=fun j=>x (Sum.inr j)

def pairInput (u v:Fin 3→K):PairInputIndex→K:=Sum.elim u v

noncomputable def pairRankWitnessPoly
    (A:(Fin 3→K)→ₗ[K]((Fin 3→K)→ₗ[K]Y)) (r s:Fin 4→Fin 3→K)
    (L:Y→ₗ[K](Fin 4→K)) : Matrix (Fin 4) (Fin 4) (MvPolynomial PairInputIndex K) :=
  fun i j=>(∑ a:Fin 3,C (L (A (Pi.single a (1:K)) (r j)) i)*X (Sum.inl a))+
    (∑ a:Fin 3,C (L (A (Pi.single a (1:K)) (s j)) i)*X (Sum.inr a))

theorem pairRankWitnessPoly_eval
    (A:(Fin 3→K)→ₗ[K]((Fin 3→K)→ₗ[K]Y)) (r s:Fin 4→Fin 3→K) (L:Y→ₗ[K](Fin 4→K))
    (x:PairInputIndex→K) (i j:Fin 4) :
    eval x (pairRankWitnessPoly A r s L i j) = L (A (firstInput x) (r j)+A (secondInput x) (s j)) i := by
  have he (w:Fin 3→K):w=∑ a:Fin 3,w a•Pi.single a (1:K):=by
    funext p;simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  simp [pairRankWitnessPoly]
  have hf (w:Fin 3→K) (v:Fin 3→K) : L (A w v) i=∑ a:Fin 3,L (A (Pi.single a (1:K)) v) i*w a := by
    conv_lhs=>rw [he w]
    simp [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [hf,hf]
  rfl

theorem generic_pair_dim_le_three_everywhere
    (A:(Fin 3→K)→ₗ[K]((Fin 3→K)→ₗ[K]Y)) (p:MvPolynomial PairInputIndex K) (hp:p≠0)
    (hopen:∀ x,eval x p≠0→Module.finrank K ((A (firstInput x)).range⊔(A (secondInput x)).range:Submodule K Y)≤3) :
    ∀ u v,Module.finrank K ((A u).range⊔(A v).range:Submodule K Y)≤3 := by
  classical
  intro u v
  by_contra! hbad
  let H:Submodule K Y:=(A u).range⊔(A v).range
  have hHd:4≤Module.finrank K H:=by change 3<Module.finrank K H at hbad;omega
  let e:=Module.finBasis K H
  let j:Fin 4↪Fin (Module.finrank K H):=⟨fun i=>⟨i.val,by omega⟩,fun i j he=>Fin.ext (congrArg (fun x:Fin (Module.finrank K H)=>x.val) he)⟩
  let w:Fin 4→Y:=fun i=>(e (j i)).val
  have hw:LinearIndependent K w := (e.linearIndependent.comp j j.injective).map' H.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have he (i:Fin 4):∃ r s:Fin 3→K,w i=A u r+A v s := by
    have hm:w i∈H:=(e (j i)).property
    obtain ⟨a,⟨r,rfl⟩,b,⟨s,rfl⟩,hab⟩:=Submodule.mem_sup.mp hm
    exact ⟨r,s,hab.symm⟩
  choose r s hrs using he
  let F:(Fin 4→K)→ₗ[K]Y:={
    toFun c:=∑ i,c i•w i
    map_add' a b:=by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' c a:=by simp [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum] }
  have hk:F.ker=⊥:=(Submodule.eq_bot_iff F.ker).mpr (fun c hc=>funext ((Fintype.linearIndependent_iff.mp hw) c hc))
  obtain ⟨L,hL⟩:=LinearMap.exists_leftInverse_of_injective F hk
  have hLw (i:Fin 4):L (w i)=Pi.single i (1:K):=by
    have hh:=LinearMap.congr_fun hL (Pi.single i (1:K))
    change L (F (Pi.single i 1))=Pi.single i 1 at hh
    have he:F (Pi.single i 1)=w i:=by change (∑ j,((Pi.single i (1:K):Fin 4→K) j)•w j)=_;simp [Pi.single_apply]
    rwa [he] at hh
  let M:=pairRankWitnessPoly A r s L
  let q:=M.det
  let x0:=pairInput u v
  have hM0:M.map (eval x0)=1 := by
    ext i j
    change eval x0 (pairRankWitnessPoly A r s L i j)=(1:Matrix (Fin 4) (Fin 4) K) i j
    rw [pairRankWitnessPoly_eval]
    change L (A u (r j)+A v (s j)) i=_
    rw [←hrs j,hLw]
    simp [Matrix.one_apply,Pi.single_apply,eq_comm]
  have hq:q≠0:=by
    intro hz
    have hh:=congrArg (eval x0) hz
    change eval x0 M.det=eval x0 0 at hh
    rw [RingHom.map_det] at hh
    change (M.map (eval x0)).det=eval x0 0 at hh
    rw [hM0,Matrix.det_one,map_zero] at hh
    exact one_ne_zero hh
  obtain ⟨x,hx⟩:∃ x:PairInputIndex→K,eval x (p*q)≠0:=by by_contra! he;exact (mul_ne_zero hp hq) (MvPolynomial.funext (by simpa using he))
  rw [map_mul] at hx
  have hgood:=hopen x (mul_ne_zero_iff.mp hx).1
  have hdet:(M.map (eval x)).det≠0:=by
    change ((eval x).mapMatrix M).det≠0
    rw [←RingHom.map_det]
    exact (mul_ne_zero_iff.mp hx).2
  have hLI:=Matrix.linearIndependent_cols_of_det_ne_zero hdet
  let B:Submodule K Y:=(A (firstInput x)).range⊔(A (secondInput x)).range
  have hspan:Submodule.span K (Set.range ((M.map (eval x)).col))≤B.map L := by
    apply Submodule.span_le.mpr
    rintro z ⟨i,rfl⟩
    refine ⟨A (firstInput x) (r i)+A (secondInput x) (s i),?_,?_⟩
    · exact B.add_mem ((show (A (firstInput x)).range≤B from le_sup_left) ⟨r i,rfl⟩)
        ((show (A (secondInput x)).range≤B from le_sup_right) ⟨s i,rfl⟩)
    · funext j
      exact (pairRankWitnessPoly_eval A r s L x j i).symm
  have hd:=Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hLI,Fintype.card_fin] at hd
  have hB:=Submodule.finrank_map_le L B
  change Module.finrank K B≤3 at hgood
  omega

#print axioms generic_pair_dim_le_three_everywhere
end M3Foundation
