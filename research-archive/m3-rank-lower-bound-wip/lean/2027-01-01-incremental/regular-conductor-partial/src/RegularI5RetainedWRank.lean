import RegularCommonZeroLinear
import RegularI5Profile
import LiteralWeakCaps
/-! Since a nonzero old station is supported on the five omitted
labels, but no two-dimensional native test bank can be supported
there, the retained W span has rank exactly eight. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem regular_I5_retained_W_rank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (hG:Gᶜ.card=5) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ):
    Module.finrank K (labelSpan (K:=K) T.W G)=8:=by
  classical
  let L:=(supportRestrict G).comp T.gammaLin
  have hSup:supported T Gᶜ L.ker:=by
    intro C hC i hi
    have hiG:i∈G:=by simpa using hi
    exact congrFun (LinearMap.mem_ker.mp hC) ⟨i,hiG⟩
  have hK0:L.ker≠⊥:=by
    have hC:Matrix.vecMulVec a s∈L.ker:=by
      apply LinearMap.mem_ker.mpr
      funext i
      change T.gamma (Matrix.vecMulVec a s) i.val=0
      by_contra hn
      exact (Finset.mem_compl.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))) i.property
    intro he
    rw [he,Submodule.mem_bot] at hC
    exact (outer_row_vec_ne_zero a s ha hs) hC
  have hK:Module.finrank K L.ker=1:=by
    have hpos:0<Module.finrank K L.ker:=Nat.pos_of_ne_zero (fun he=>hK0 (Submodule.finrank_eq_zero.mp he))
    by_contra hn
    have hh:=native_two_support h Gᶜ L.ker hSup (by omega)
    rw [Fintype.card_fin,hG] at hh
    omega
  have hdim:=L.finrank_range_add_finrank_ker
  simp only [hK,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] at hdim
  have hR:L.range=T.testCode.map (supportRestrict G):=by
    change ((supportRestrict G).comp T.gammaLin).range=_
    rw [LinearMap.range_comp]
    rfl
  rw [hR,literal_test_restriction_rank T G] at hdim
  omega

#print axioms regular_I5_retained_W_rank
end M3Atoms
