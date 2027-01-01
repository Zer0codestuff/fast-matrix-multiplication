import NormalShape627
/-! An isolated native coordinate forces a solo coefficient to vanish.
This is used only after the remaining old and unknown labels have
been explicitly killed. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem single_probe_zero627 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (A:M3Low223.Mat3 (K:=K)) (j:Fin 21) (q s t p:Fin 3)
    (hn:(if s=t then A q p else 0)=0)
    (hz:∀i≠j,T.alpha A i*T.V i q s*T.W i t p=0)
    (hv:T.V j q s≠0) (hw:T.W j t p≠0):T.alpha A j=0:=by
  have he:=h.alpha_slice A q s t p
  rw [hn] at he
  rw [Finset.sum_eq_single j] at he
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hw)).resolve_right hv
  · intro i hi hne;exact hz i hne
  · simp

theorem rankOne_new_of_contained627 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a r:Vec3 K) (ha:a≠0) (hr:r≠0) (G:Finset (Fin 21)) (hc:G.card=3)
    (hs:activeSlice T (Matrix.vecMulVec a r)⊆G):CAtom T G:=by
  have hmass:=rankOne_support_mass h a r ha hr
  simp only [Fintype.card_fin] at hmass
  have he:activeSlice T (Matrix.vecMulVec a r)=G:=Finset.eq_of_subset_of_card_le hs (by omega)
  exact ⟨hc,a,r,ha,hr,he⟩

#print axioms single_probe_zero627
#print axioms rankOne_new_of_contained627
end M3Low627
