import TwoTriangleStations

/-! All six physical shears originate from the exact reciprocal actual
station frames. Their order is exactly x0...x5 of the raw certified
TwoTriangleChart. Proportionality is retained literally, not assumed
normalized until the subsequent per-term scaling step. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

structure ShearOne (u v:Fin 3→Vec3 K) where
  x:K
  row0:sameRay (u 0) ![1,1,0]
  row1:sameRay (u 1) ![0,1,0]
  row2:sameRay (u 2) ![0,-x,1]
  col0:sameRay (v 0) ![1,0,0]
  col1:sameRay (v 1) ![-1,1,x]
  col2:sameRay (v 2) ![0,0,1]

structure ShearTwo (u v:Fin 3→Vec3 K) where
  x:K
  row0:sameRay (u 0) ![0,1,0]
  row1:sameRay (u 1) ![1,0,x]
  row2:sameRay (u 2) ![0,0,1]
  col0:sameRay (v 0) ![0,1,0]
  col1:sameRay (v 1) ![1,0,0]
  col2:sameRay (v 2) ![-x,0,1]

noncomputable def ShearOne.ofTriple {L R:Fin 3→Mat3 K} {a r:Vec3 K}
    (Z:ReciprocalTriple L R a r) (hu0:sameRay (Z.row 0) ![1,1,0])
    (hu1:sameRay (Z.row 1) ![0,1,0]) (hv0:sameRay (Z.col 0) ![1,0,0]):
    ShearOne Z.row Z.col:=by
  let H:=reciprocal_type_one Z.row Z.col hu0 hu1 hv0 Z.off Z.diag
  let x:=Classical.choose H
  have he:=Classical.choose_spec H
  exact ⟨x,hu0,hu1,he.2.2,hv0,he.1,he.2.1⟩
noncomputable def ShearTwo.ofTriple {L R:Fin 3→Mat3 K} {a r:Vec3 K}
    (Z:ReciprocalTriple L R a r) (hu0:sameRay (Z.row 0) ![0,1,0])
    (hv0:sameRay (Z.col 0) ![0,1,0]) (hv1:sameRay (Z.col 1) ![1,0,0]):
    ShearTwo Z.row Z.col:=by
  let H:=reciprocal_type_two Z.row Z.col hu0 hv0 hv1 Z.off Z.diag
  let x:=Classical.choose H
  have he:=Classical.choose_spec H
  exact ⟨x,hu0,he.1,he.2.1,hv0,hv1,he.2.2⟩

variable {I:Type*} [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns222}
namespace TriangleNormal
variable (N:TriangleNormal (K:=K) F) (L:TwoTriangleLabeling F)


noncomputable def shearA0:ShearOne (N.Astation L 0).row (N.Astation L 0).col:=by
  let Z:=N.Astation L 0
  apply ShearOne.ofTriple Z
  · apply Z.rowRay (triCol_ne (0:Fin 2)) 0 ![1,1,0]
    change ∃d:Vec3 K,N.V L 0=dyad d ![1,1,0]
    simpa [flip2] using N.V_C L 0 1 (by decide)
  · apply Z.rowRay (triCol_ne (0:Fin 2)) 1 ![0,1,0]
    change ∃d:Vec3 K,N.V L 2=dyad d ![0,1,0]
    simpa [flip2] using N.V_C L 2 0 (by decide)
  · apply Z.colRay (triRow_ne (0:Fin 2)) 0 ![1,0,0]
    change ∃d:Vec3 K,N.W L 0=dyad ![1,0,0] d
    simpa [flip2] using N.W_B L 0 1 (by decide)

noncomputable def shearA1:ShearTwo (N.Astation L 1).row (N.Astation L 1).col:=by
  let Z:=N.Astation L 1
  apply ShearTwo.ofTriple Z
  · apply Z.rowRay (triCol_ne (1:Fin 2)) 0 ![0,1,0]
    change ∃d:Vec3 K,N.V L 1=dyad d ![0,1,0]
    simpa [flip2] using N.V_C L 1 0 (by decide)
  · apply Z.colRay (triRow_ne (1:Fin 2)) 0 ![0,1,0]
    change ∃d:Vec3 K,N.W L 1=dyad ![0,1,0] d
    simpa [flip2] using N.W_B L 1 0 (by decide)
  · apply Z.colRay (triRow_ne (1:Fin 2)) 1 ![1,0,0]
    change ∃d:Vec3 K,N.W L 3=dyad ![1,0,0] d
    simpa [flip2] using N.W_B L 3 1 (by decide)

noncomputable def shearB0:ShearTwo (N.Bstation L 0).row (N.Bstation L 0).col:=by
  let Z:=N.Bstation L 0
  apply ShearTwo.ofTriple Z
  · apply Z.rowRay (triCol_ne (flip2 (0:Fin 2))) 0 ![0,1,0]
    change ∃d:Vec3 K,N.W L 1=dyad d ![0,1,0]
    simpa [flip2] using N.W_A L 1 1 (by decide)
  · apply Z.colRay (triRow_ne (flip2 (0:Fin 2))) 0 ![0,1,0]
    change ∃d:Vec3 K,N.U L 1=dyad ![0,1,0] d
    simpa [flip2] using N.U_C L 1 0 (by decide)
  · apply Z.colRay (triRow_ne (flip2 (0:Fin 2))) 1 ![1,0,0]
    change ∃d:Vec3 K,N.U L 4=dyad ![1,0,0] d
    simpa [flip2] using N.U_C L 4 1 (by decide)

noncomputable def shearB1:ShearOne (N.Bstation L 1).row (N.Bstation L 1).col:=by
  let Z:=N.Bstation L 1
  apply ShearOne.ofTriple Z
  · apply Z.rowRay (triCol_ne (flip2 (1:Fin 2))) 0 ![1,1,0]
    change ∃d:Vec3 K,N.W L 0=dyad d ![1,1,0]
    simpa [flip2] using N.W_A L 0 0 (by decide)
  · apply Z.rowRay (triCol_ne (flip2 (1:Fin 2))) 1 ![0,1,0]
    change ∃d:Vec3 K,N.W L 3=dyad d ![0,1,0]
    simpa [flip2] using N.W_A L 3 1 (by decide)
  · apply Z.colRay (triRow_ne (flip2 (1:Fin 2))) 0 ![1,0,0]
    change ∃d:Vec3 K,N.U L 0=dyad ![1,0,0] d
    simpa [flip2] using N.U_C L 0 1 (by decide)

noncomputable def shearC0:ShearTwo (N.Cstation L 0).row (N.Cstation L 0).col:=by
  let Z:=N.Cstation L 0
  apply ShearTwo.ofTriple Z
  · apply Z.rowRay (triCol_ne (flip2 (0:Fin 2))) 0 ![0,1,0]
    change ∃d:Vec3 K,N.U L 1=dyad d ![0,1,0]
    simpa [flip2] using N.U_B L 1 0 (by decide)
  · apply Z.colRay (triRow_ne (flip2 (0:Fin 2))) 0 ![0,1,0]
    change ∃d:Vec3 K,N.V L 1=dyad ![0,1,0] d
    simpa [flip2] using N.V_A L 1 1 (by decide)
  · apply Z.colRay (triRow_ne (flip2 (0:Fin 2))) 1 ![1,0,0]
    change ∃d:Vec3 K,N.V L 2=dyad ![1,0,0] d
    simpa [flip2] using N.V_A L 2 0 (by decide)

noncomputable def shearC1:ShearOne (N.Cstation L 1).row (N.Cstation L 1).col:=by
  let Z:=N.Cstation L 1
  apply ShearOne.ofTriple Z
  · apply Z.rowRay (triCol_ne (flip2 (1:Fin 2))) 0 ![1,1,0]
    change ∃d:Vec3 K,N.U L 0=dyad d ![1,1,0]
    simpa [flip2] using N.U_B L 0 1 (by decide)
  · apply Z.rowRay (triCol_ne (flip2 (1:Fin 2))) 1 ![0,1,0]
    change ∃d:Vec3 K,N.U L 4=dyad d ![0,1,0]
    simpa [flip2] using N.U_B L 4 0 (by decide)
  · apply Z.colRay (triRow_ne (flip2 (1:Fin 2))) 0 ![1,0,0]
    change ∃d:Vec3 K,N.V L 0=dyad ![1,0,0] d
    simpa [flip2] using N.V_A L 0 0 (by decide)

end TriangleNormal
#print axioms TriangleNormal.shearA0
#print axioms TriangleNormal.shearA1
#print axioms TriangleNormal.shearB0
#print axioms TriangleNormal.shearB1
#print axioms TriangleNormal.shearC0
#print axioms TriangleNormal.shearC1
end M3TwoTriangle
