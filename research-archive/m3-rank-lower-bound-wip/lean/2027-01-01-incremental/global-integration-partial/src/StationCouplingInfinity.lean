import StationPairBasis
import FirstConductorIntegration

/-! The configured pivot complement is genuinely disjoint, or its
only nonzero infinity node is the old station. Two proportional
normalised evaluation rays are equal because 1 belongs to the mask. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem mask_eval_equal_of_common_endpoint
    (M:Submodule K (I→K)) (h1:(1:I→K)∈M)
    (m0 m1 m2:M) (hspan:K∙m0⊔K∙m1⊔K∙m2=⊤)
    (i k:I) (hi0:m0.val i=0) (hi1:m1.val i=0)
    (hk0:m0.val k=0) (hk1:m1.val k=0) (hk2:m2.val k≠0) :
    ∀ m:M,m.val i=m.val k := by
  let r:=m2.val i/m2.val k
  let f:M→ₗ[K]K:=((LinearMap.proj i).comp M.subtype)-r • ((LinearMap.proj k).comp M.subtype)
  have he(m:M):f m=m.val i-r*m.val k:=rfl
  have h0:m0∈f.ker:=by
    apply LinearMap.mem_ker.mpr
    rw [he,hi0,hk0,mul_zero,sub_self]
  have h1':m1∈f.ker:=by
    apply LinearMap.mem_ker.mpr
    rw [he,hi1,hk1,mul_zero,sub_self]
  have h2:m2∈f.ker:=by
    apply LinearMap.mem_ker.mpr
    rw [he,show r*m2.val k=m2.val i by dsimp [r];exact div_mul_cancel₀ _ hk2,sub_self]
  have hle:K∙m0⊔K∙m1⊔K∙m2≤f.ker:=sup_le (sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr h0)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr h1'))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr h2)
  rw [hspan] at hle
  have hzero(m:M):f m=0:=LinearMap.mem_ker.mp (hle (Submodule.mem_top))
  have hR:r=1 := by
    have hh:=hzero ⟨1,h1⟩
    rw [he] at hh
    change 1-r*1=0 at hh
    rw [mul_one] at hh
    exact (sub_eq_zero.mp hh).symm
  intro m
  have hh:=hzero m
  rw [he,hR,one_mul] at hh
  exact sub_eq_zero.mp hh

theorem mask_eval_same_physical_column
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (i k:I) (h:∀ m:T.maskSpace eta,m.val i=m.val k) :
    (T.U i).mulVec eta=(T.U k).mulVec eta := by
  funext p
  let u:Fin 3→K:=Pi.single p 1
  have hh:=h ⟨T.maskLin eta u,⟨u,rfl⟩⟩
  change T.maskLin eta u i=T.maskLin eta u k at hh
  rw [T.maskLin_dot,T.maskLin_dot] at hh
  simpa [u,single_dotProduct] using hh

theorem station_coupling_infinity_exact
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u0:Fin 3→K)
    (hn:∀ i,T.maskLin eta u0 i=1) (hpoint:EvalPointCapacity T eta)
    (G:Finset I) (hG:G.card=3) (k:I) (hk:k∈G)
    (hSame:∀ i∈G,(T.U i).mulVec eta=(T.U k).mulVec eta)
    (d0 d1:I→K) (hd0:d0 k≠0) (hd1:d1 k=0)
    (m0 m1 m2:T.maskSpace eta) (hspan:K∙m0⊔K∙m1⊔K∙m2=⊤)
    (hver:∀ i,d0 i≠0∨d1 i≠0→∃ c:K,c≠0∧m0.val i=c*d1 i^2∧
      m1.val i= -c*d0 i*d1 i∧m2.val i=c*d0 i^2) :
    (∀ i∈G,d1 i=0) ∧ (∀ i,d0 i≠0→d1 i=0→i∈G) := by
  classical
  have h1:(1:I→K)∈T.maskSpace eta:=⟨u0,funext hn⟩
  obtain ⟨c,hc,h0,h1',h2⟩:=hver k (Or.inl hd0)
  have hk0:m0.val k=0:=by simpa [hd1] using h0
  have hk1:m1.val k=0:=by simpa [hd1] using h1'
  have hk2:m2.val k≠0:=by rw [h2];exact mul_ne_zero hc (pow_ne_zero _ hd0)
  constructor
  · intro i hi
    by_contra hn1
    obtain ⟨c',hc',h0',_,_⟩:=hver i (Or.inr hn1)
    obtain ⟨u,hu⟩:=m0.property
    have h0eq:m0.val i=m0.val k := by
      rw [←hu,T.maskLin_dot,T.maskLin_dot,hSame i hi]
    rw [h0',hk0] at h0eq
    exact (mul_ne_zero hc' (pow_ne_zero _ hn1)) h0eq
  · intro i hi0 hi1
    by_contra hI
    obtain ⟨c',hc',h0',h1'',_⟩:=hver i (Or.inl hi0)
    have hi0':m0.val i=0:=by simpa [hi1] using h0'
    have hi1':m1.val i=0:=by simpa [hi1] using h1''
    have he:=mask_eval_equal_of_common_endpoint (T.maskSpace eta) h1 m0 m1 m2 hspan i k hi0' hi1' hk0 hk1 hk2
    have hp:=mask_eval_same_physical_column T eta i k he
    let a:=(T.U k).mulVec eta
    have ha:a≠0:=by
      intro he
      have hh:=hn k
      rw [T.maskLin_dot,show (T.U k).mulVec eta=a from rfl,he,dotProduct_zero] at hh
      exact zero_ne_one hh
    have hcap:=hpoint a ha (insert i G) (fun l hl=>by
      rcases Finset.mem_insert.mp hl with rfl|hl
      · rw [hp];exact Submodule.mem_span_singleton_self _
      · rw [hSame l hl];exact Submodule.mem_span_singleton_self _)
    rw [Finset.card_insert_of_notMem hI,hG] at hcap
    omega

set_option pp.fullNames true
#print axioms mask_eval_equal_of_common_endpoint
#print axioms mask_eval_same_physical_column
#print axioms station_coupling_infinity_exact
end M3Integration
