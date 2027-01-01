import T2CriticalSetup
import InactiveBetaRestriction
import Mathlib.Algebra.MvPolynomial.Funext
/-! Critical t=2 native mask data in one finite affine chart of all
active conductor directions. A single generic change of the second
basis avoids the finitely many projective infinities. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

structure CriticalSecondData (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) where
  z0 : T.secondZ eta
  z1 : T.secondZ eta
  zspan : ∀ z:T.secondZ eta,∃ a b:K,z=a•z0+b•z1
  zind : ∀ a b:K,(a≠0∨b≠0)→a•z0+b•z1≠0
  zfull : ∀ i:I,¬secondInactive T eta i→z1.val i≠0
  u0 : Fin 3→K
  u1 : Fin 3→K
  u2 : Fin 3→K
  uspan : ∀ u:Fin 3→K,∃ a b c:K,u=a•u0+b•u1+c•u2
  coordinates : ∀ i:I,¬secondInactive T eta i→
    ∃ c:K,c≠0 ∧ T.maskLin eta u0 i=c*z1.val i^2∧
      T.maskLin eta u1 i= -c*z0.val i*z1.val i∧T.maskLin eta u2 i=c*z0.val i^2

namespace CriticalSecondData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

def t (S:CriticalSecondData T eta) (i:I):K:= -S.z0.val i/S.z1.val i

def rho (S:CriticalSecondData T eta) (i:I):K:=T.maskLin eta S.u0 i

theorem rho_nonzero (S:CriticalSecondData T eta) (i:I) (hi:¬secondInactive T eta i) :
    S.rho i≠0 := by
  obtain ⟨c,hc,h0,_,_⟩:=S.coordinates i hi
  change T.maskLin eta S.u0 i≠0
  rw [h0]
  exact mul_ne_zero hc (pow_ne_zero _ (S.zfull i hi))

theorem affine_coords (S:CriticalSecondData T eta) (i:I) (hi:¬secondInactive T eta i) :
    T.maskLin eta S.u1 i=S.rho i*S.t i∧
    T.maskLin eta S.u2 i=S.rho i*(S.t i)^2 := by
  obtain ⟨c,hc,h0,h1,h2⟩:=S.coordinates i hi
  unfold rho t
  rw [h0,h1,h2]
  constructor <;> field_simp [S.zfull i hi] <;> ring

theorem uind (S:CriticalSecondData T eta) : LinearIndependent K (![S.u0,S.u1,S.u2]:Fin 3→Fin 3→K) := by
  let L:=Submodule.span K (Set.range (![S.u0,S.u1,S.u2]:Fin 3→Fin 3→K))
  have hL:L=⊤:=by
    apply top_le_iff.mp
    intro u hu
    obtain ⟨a,b,c,rfl⟩:=S.uspan u
    exact L.add_mem (L.add_mem (L.smul_mem a (Submodule.subset_span ⟨0,rfl⟩))
      (L.smul_mem b (Submodule.subset_span ⟨1,rfl⟩))) (L.smul_mem c (Submodule.subset_span ⟨2,rfl⟩))
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin 3)=Module.finrank K L
  rw [hL,finrank_top,Module.finrank_fintype_fun_eq_card]

theorem relation0 (S:CriticalSecondData T eta) :
    T.maskLin eta S.u0*S.z0.val+T.maskLin eta S.u1*S.z1.val=0:=by
  funext i
  by_cases hi:secondInactive T eta i
  · simp [hi S.z0,hi S.z1]
  · obtain ⟨c,hc,h0,h1,h2⟩:=S.coordinates i hi
    change T.maskLin eta S.u0 i*S.z0.val i+T.maskLin eta S.u1 i*S.z1.val i=0
    rw [h0,h1];ring

theorem relation1 (S:CriticalSecondData T eta) :
    T.maskLin eta S.u1*S.z0.val+T.maskLin eta S.u2*S.z1.val=0:=by
  funext i
  by_cases hi:secondInactive T eta i
  · simp [hi S.z0,hi S.z1]
  · obtain ⟨c,hc,h0,h1,h2⟩:=S.coordinates i hi
    change T.maskLin eta S.u1 i*S.z0.val i+T.maskLin eta S.u2 i*S.z1.val i=0
    rw [h1,h2];ring
end CriticalSecondData

theorem MatrixTape.BrentExact.critical_second_affine_data
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (hq:Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))=4) :
    Nonempty (CriticalSecondData T eta) := by
  classical
  obtain ⟨a,b,hZ,hZi⟩:=exists_basisPair_of_finrank_two ht
  let J:={i:I//¬secondInactive T eta i}
  have hone (i:J):a.val i.val≠0∨b.val i.val≠0:=by
    by_contra! hz
    apply i.property
    intro z
    obtain ⟨u,v,rfl⟩:=hZ z
    change u*a.val i.val+v*b.val i.val=0
    simp [hz.1,hz.2]
  let f (i:J):MvPolynomial Unit K:=C (a.val i.val)+C (b.val i.val)*X ()
  have hf (i:J):f i≠0:=by
    intro he
    have hh:=congrArg (eval (fun _:Unit=>0)) he
    have hh':=congrArg (eval (fun _:Unit=>1)) he
    have ha:a.val i.val=0:=by simpa [f] using hh
    have hb:b.val i.val=0:=by simpa [f,ha] using hh'
    exact (hone i).elim (fun h=>h ha) (fun h=>h hb)
  obtain ⟨x,hx⟩:=MMRank.exists_eval_all_ne_zero f hf
  let z0:=b
  let z1:=a+x ()•b
  have hfull (i:I) (hi:¬secondInactive T eta i):z1.val i≠0:=by
    have hh:=hx ⟨i,hi⟩
    change a.val i+x ()*b.val i≠0
    simpa [f,mul_comm] using hh
  have hspan (z:T.secondZ eta):∃ u v:K,z=u•z0+v•z1:=by
    obtain ⟨u,v,rfl⟩:=hZ z
    refine ⟨v-u*x (),u,?_⟩
    change u•a+v•b=(v-u*x ())•b+u•(a+x ()•b)
    apply Subtype.ext
    funext i
    change u*a.val i+v*b.val i=(v-u*x ())*b.val i+u*(a.val i+x ()*b.val i)
    ring
  have hInd (u v:K) (hUV:u≠0∨v≠0):u•z0+v•z1≠0:=by
    intro he
    change u•b+v•(a+x ()•b)=0 at he
    rw [smul_add,smul_smul] at he
    have heq:v•a+(u+v*x ())•b=0:=by rw [←he,add_smul];abel
    by_cases hv:v=0
    · have hu:u≠0:=hUV.resolve_right (fun h=>h hv)
      apply hZi 0 u (Or.inr hu)
      simpa [hv] using heq
    · exact hZi v (u+v*x ()) (Or.inl hv) heq
  obtain ⟨u0,u1,u2,hu,hcoord⟩:=h.critical_second_mask_coordinates_basis eta heta h1 hnz z0 z1 hspan hInd hq
  exact ⟨⟨z0,z1,hspan,hInd,hfull,u0,u1,u2,hu,fun i hi=>hcoord i (Or.inr (hfull i hi))⟩⟩

#print axioms CriticalSecondData.relation0
#print axioms CriticalSecondData.relation1
#print axioms MatrixTape.BrentExact.critical_second_affine_data
end M3Foundation
