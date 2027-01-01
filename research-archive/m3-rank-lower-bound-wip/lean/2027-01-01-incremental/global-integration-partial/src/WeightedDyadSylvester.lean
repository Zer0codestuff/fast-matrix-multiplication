import DyadSelectors

/-! Weighted Sylvester inequality for a genuine flattened subtotal.
Each nonzero weight can be absorbed in one of the held banks. This
is not an estimate of tensor rank by grouped literal capacity. -/
noncomputable section
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
open scoped BigOperators Matrix
variable {F P Q J:Type*} [Field F] [Fintype P] [Fintype Q] [Fintype J]

theorem weighted_dyad_sylvester (a:J→P→F) (b:J→Q→F) (w:J→F)
    (hw:∀j,w j≠0):
    Module.finrank F (Submodule.span F (Set.range a))+
      Module.finrank F (Submodule.span F (Set.range b))≤
      Fintype.card J+(∑j,w j • Matrix.vecMulVec (a j) (b j)).rank := by
  let f:(Q→F)→ₗ[F](J→F):=evalBank b
  let g:(J→F)→ₗ[F](P→F):=bankMap (fun j=>w j • a j)
  let C:Matrix P Q F:=∑j,w j • Matrix.vecMulVec (a j) (b j)
  have he:g.comp f=C.mulVecLin:=by
    apply LinearMap.ext
    intro x
    funext p
    change (∑j,dotProduct (b j) x • (w j • a j)) p=C.mulVec x p
    have hEntry(j:J):(Matrix.vecMulVec (a j) (b j)).mulVec x p=dotProduct (b j) x*a j p:=by
      change (∑q,a j p*b j q*x q)=dotProduct (b j) x*a j p
      simp_rw [mul_assoc,←Finset.mul_sum]
      change a j p*dotProduct (b j) x=dotProduct (b j) x*a j p
      ring
    simp only [C,Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hEntry]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have h:=sylvester_dim f g
  rw [evalBank_rank,bankMap_range,weighted_span a w hw,he,Matrix.finrank_range_mulVecLin,
    Module.finrank_fintype_fun_eq_card] at h
  simpa [C,add_comm] using h

set_option pp.fullNames true
#print axioms weighted_dyad_sylvester
end M3Integration
