import TwoTriangleNormalAxes

/-! Literal reciprocal support geometry in the normalized chart, with
every known label and every opposite station tracked. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns222}

theorem triCol_ne (j:Fin 2):(triColStd j:Vec3 K)≠0:=basisE_ne _
theorem triRow_ne (j:Fin 2):(triRowStd j:Vec3 K)≠0:=by
  intro h;have hh:=congrFun h (1:Fin 3)
  fin_cases j <;>simp [triRowStd] at hh

namespace TwoTriangleLabeling
variable (L:TwoTriangleLabeling F)

theorem designated_mem (l:Fin 11) (b j:Nat) (hb:b<3) (hj:j<ns222.size b):
    L.designated l∈F.supports b j↔labAt (labelTwoTriangle l) b=j:=by
  have hs:∀a<3,ns222.size a≤5:=by
    intro a ha;have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;>decide
  rw [←F.label_mem hs b j (L.designated l) hb hj,L.correct]

end TwoTriangleLabeling

namespace TriangleNormal
variable (N:TriangleNormal (K:=K) F) (L:TwoTriangleLabeling F)
def U (l:Fin 11):Mat3 K:=N.T.U (L.designated l)
def V (l:Fin 11):Mat3 K:=N.T.V (L.designated l)
def W (l:Fin 11):Mat3 K:=N.T.W (L.designated l)

theorem U_ne (hI:Fintype.card I≤21) (l:Fin 11):N.U L l≠0:=
  minimal_U_nonzero (exact_minimal21 N.exact hI) _
theorem V_ne (hI:Fintype.card I≤21) (l:Fin 11):N.V L l≠0:=
  minimal_U_nonzero (minimal_rotate (exact_minimal21 N.exact hI)) _
theorem W_ne (hI:Fintype.card I≤21) (l:Fin 11):N.W L l≠0:=
  minimal_U_nonzero (minimal_rotate (minimal_rotate (exact_minimal21 N.exact hI))) _


theorem card_A (j:Fin 2):(activeSlice N.T.rotate (normalA (K:=K) j)).card=3:=by
  rw [N.A_support];exact F.size3 0 j (by decide) j.isLt
theorem mem_A (l:Fin 11) (j:Fin 2) (h:labAt (labelTwoTriangle l) 0=j):
    L.designated l∈activeSlice N.T.rotate (normalA (K:=K) j):=by
  rw [N.A_support];exact (L.designated_mem l 0 j (by decide) j.isLt).mpr h

theorem V_A (l:Fin 11) (j:Fin 2) (h:labAt (labelTwoTriangle l) 0=j):
    ∃v:Vec3 K,N.V L l=dyad (triColStd j) v:=
  atom_held_left_dyad N.exact.rotate _ _ (triCol_ne j) (triRow_ne j)
    (N.card_A j) _ (N.mem_A L l j h)
theorem W_A (l:Fin 11) (j:Fin 2) (h:labAt (labelTwoTriangle l) 0=j):
    ∃v:Vec3 K,N.W L l=dyad v (triRowStd j):=
  atom_held_right_dyad N.exact.rotate _ _ (triCol_ne j) (triRow_ne j)
    (N.card_A j) _ (N.mem_A L l j h)

theorem Across (l m:Fin 11) (j:Fin 2) (hl:labAt (labelTwoTriangle l) 0=j)
    (hm:labAt (labelTwoTriangle m) 0=j) (hne:l≠m):
    N.V L m*N.W L l=0:=
  atom_held_cross_zero N.exact.rotate _ _ (triCol_ne j) (triRow_ne j) (N.card_A j) _ _
    (N.mem_A L l j hl) (N.mem_A L m j hm) (fun he=>hne (L.injective he))

theorem Aown (l:Fin 11) (j:Fin 2) (hl:labAt (labelTwoTriangle l) 0=j):
    N.T.alpha (normalA (K:=K) j) (L.designated l) • (N.V L l*N.W L l)=normalA (K:=K) j:=
  atom_held_own N.exact.rotate _ _ (triCol_ne j) (triRow_ne j) (N.card_A j) _
    (N.mem_A L l j hl)

theorem card_B (j:Fin 2):(activeSlice N.T.rotate.rotate (normalB (K:=K) j)).card=3:=by
  rw [N.B_support];exact F.size3 1 j (by decide) j.isLt
theorem mem_B (l:Fin 11) (j:Fin 2) (h:labAt (labelTwoTriangle l) 1=j):
    L.designated l∈activeSlice N.T.rotate.rotate (normalB (K:=K) j):=by
  rw [N.B_support];exact (L.designated_mem l 1 j (by decide) j.isLt).mpr h

theorem W_B (l:Fin 11) (j:Fin 2) (h:labAt (labelTwoTriangle l) 1=j):
    ∃v:Vec3 K,N.W L l=dyad (triColStd (flip2 j)) v:=
  atom_held_left_dyad N.exact.rotate.rotate _ _ (triCol_ne (flip2 j)) (triRow_ne (flip2 j))
    (N.card_B j) _ (N.mem_B L l j h)
theorem U_B (l:Fin 11) (j:Fin 2) (h:labAt (labelTwoTriangle l) 1=j):
    ∃v:Vec3 K,N.U L l=dyad v (triRowStd (flip2 j)):=
  atom_held_right_dyad N.exact.rotate.rotate _ _ (triCol_ne (flip2 j)) (triRow_ne (flip2 j))
    (N.card_B j) _ (N.mem_B L l j h)

theorem Bcross (l m:Fin 11) (j:Fin 2) (hl:labAt (labelTwoTriangle l) 1=j)
    (hm:labAt (labelTwoTriangle m) 1=j) (hne:l≠m):
    N.W L m*N.U L l=0:=
  atom_held_cross_zero N.exact.rotate.rotate _ _ (triCol_ne (flip2 j)) (triRow_ne (flip2 j)) (N.card_B j) _ _
    (N.mem_B L l j hl) (N.mem_B L m j hm) (fun he=>hne (L.injective he))

theorem Bown (l:Fin 11) (j:Fin 2) (hl:labAt (labelTwoTriangle l) 1=j):
    N.T.beta (normalB (K:=K) j) (L.designated l) • (N.W L l*N.U L l)=normalB (K:=K) j:=
  atom_held_own N.exact.rotate.rotate _ _ (triCol_ne (flip2 j)) (triRow_ne (flip2 j)) (N.card_B j) _
    (N.mem_B L l j hl)

theorem card_C (j:Fin 2):(activeSlice N.T (normalC (K:=K) j)).card=3:=by
  rw [N.C_support];exact F.size3 2 j (by decide) j.isLt
theorem mem_C (l:Fin 11) (j:Fin 2) (h:labAt (labelTwoTriangle l) 2=j):
    L.designated l∈activeSlice N.T (normalC (K:=K) j):=by
  rw [N.C_support];exact (L.designated_mem l 2 j (by decide) j.isLt).mpr h

theorem U_C (l:Fin 11) (j:Fin 2) (h:labAt (labelTwoTriangle l) 2=j):
    ∃v:Vec3 K,N.U L l=dyad (triColStd (flip2 j)) v:=
  atom_held_left_dyad N.exact _ _ (triCol_ne (flip2 j)) (triRow_ne (flip2 j))
    (N.card_C j) _ (N.mem_C L l j h)
theorem V_C (l:Fin 11) (j:Fin 2) (h:labAt (labelTwoTriangle l) 2=j):
    ∃v:Vec3 K,N.V L l=dyad v (triRowStd (flip2 j)):=
  atom_held_right_dyad N.exact _ _ (triCol_ne (flip2 j)) (triRow_ne (flip2 j))
    (N.card_C j) _ (N.mem_C L l j h)

theorem Ccross (l m:Fin 11) (j:Fin 2) (hl:labAt (labelTwoTriangle l) 2=j)
    (hm:labAt (labelTwoTriangle m) 2=j) (hne:l≠m):
    N.U L m*N.V L l=0:=
  atom_held_cross_zero N.exact _ _ (triCol_ne (flip2 j)) (triRow_ne (flip2 j)) (N.card_C j) _ _
    (N.mem_C L l j hl) (N.mem_C L m j hm) (fun he=>hne (L.injective he))

theorem Cown (l:Fin 11) (j:Fin 2) (hl:labAt (labelTwoTriangle l) 2=j):
    N.T.gamma (normalC (K:=K) j) (L.designated l) • (N.U L l*N.V L l)=normalC (K:=K) j:=
  atom_held_own N.exact _ _ (triCol_ne (flip2 j)) (triRow_ne (flip2 j)) (N.card_C j) _
    (N.mem_C L l j hl)

end TriangleNormal
#print axioms TriangleNormal.Across
#print axioms TriangleNormal.Bcross
#print axioms TriangleNormal.Ccross
#print axioms TriangleNormal.Aown
#print axioms TriangleNormal.Bown
#print axioms TriangleNormal.Cown
end M3TwoTriangle
