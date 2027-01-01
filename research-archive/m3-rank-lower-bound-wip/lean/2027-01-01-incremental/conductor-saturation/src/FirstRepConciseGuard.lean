import T2ConciseProduct
/-! Full evaluation span of one first-conductor support is exactly the
native conciseness needed by the t=2 symmetrizer obstruction. -/
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K] [Infinite K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty P] [Nonempty Q]

def firstRepEvalSpan (T : MatrixTape K P Q S I) (eta:Q→K) (d:I→K) : Submodule K (P→K) :=
    Submodule.span K (Set.range fun i:{i // d i≠0} => (T.U i.val).mulVec eta)

theorem MatrixTape.BrentExact.firstRepLin_injective_of_full_evalSpan
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta:Q→K) (d:T.conductorD eta)
    (hspan:firstRepEvalSpan T eta d.val=⊤) : Function.Injective (h.firstRepLin eta d) := by
  classical
  intro u v he
  have hz : h.firstRepLin eta d (u-v)=0 := by rw [map_sub,he,sub_self]
  let f := dotLin (u-v)
  have hle : firstRepEvalSpan T eta d.val≤f.ker := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    have hh := h.gamma_firstRepLin eta d (u-v) i.val
    rw [hz] at hh
    change T.gammaLin 0 i.val=T.maskLin eta (u-v) i.val*d.val i.val at hh
    rw [map_zero,Pi.zero_apply,T.maskLin_dot] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right i.property
  rw [hspan] at hle
  have hf : f=0 := by
    apply LinearMap.ext
    intro x
    exact hle (Submodule.mem_top : x∈(⊤:Submodule K (P→K)))
  apply sub_eq_zero.mp
  apply dotLin_injective
  simpa [f] using hf

theorem MatrixTape.BrentExact.secondProduct_le_four_of_full_first_eval
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta:Q→K) (heta:eta≠0)
    (hP:Fintype.card P=3) (hQ:Fintype.card Q=3) (hS:Fintype.card S=3)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (h1:1∈T.maskSpace eta)
    (hnz:∀ u:P→K,u≠0→∀ B:Matrix S Q K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hl:Module.finrank K (h.secondResponseSpace eta)≤5)
    (d:T.conductorD eta) (hspan:firstRepEvalSpan T eta d.val=⊤) :
    Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))≤4 :=
  h.secondProduct_le_four_of_concise_firstRep eta heta hP hQ hS ht h1 hnz hl d.val
    (h.firstRepLin eta d) (h.gamma_firstRepLin eta d) (h.firstRepLin_injective_of_full_evalSpan eta d hspan)

#print axioms MatrixTape.BrentExact.firstRepLin_injective_of_full_evalSpan
#print axioms MatrixTape.BrentExact.secondProduct_le_four_of_full_first_eval
end M3Foundation
