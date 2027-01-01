import TwoTriangleShearExtraction
import TwoTriangleChartExtras

/-! Each non-own literal matrix has its exact raw-chart ray. Own solo
matrices are deliberately still arbitrary. The six shear parameters
are those extracted from actual reciprocal stations. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def matRay (U V:Mat3 K):Prop:=∃c:K,c≠0∧U=c • V

theorem ReciprocalTriple.leftRay {L R:Fin 3→Mat3 K} {a r:Vec3 K}
    (Z:ReciprocalTriple L R a r) (i:Fin 3) (b:Vec3 K) (h:sameRay (Z.row i) b):
    matRay (L i) (dyad a b):=by
  obtain ⟨c,hc,he⟩:=h
  refine ⟨c,hc,?_⟩
  rw [Z.left_eq,he]
  ext p q
  simp [dyad,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] <;>ring

theorem ReciprocalTriple.rightRay {L R:Fin 3→Mat3 K} {a r:Vec3 K}
    (Z:ReciprocalTriple L R a r) (i:Fin 3) (b:Vec3 K) (h:sameRay (Z.col i) b):
    matRay (R i) (dyad b r):=by
  obtain ⟨c,hc,he⟩:=h
  refine ⟨c,hc,?_⟩
  rw [Z.right_eq,he]
  ext p q
  simp [dyad,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] <;>ring

@[simp] theorem rawDyad_eq (a b:Vec3 K):M3Foundation.TwoTriangle.dyad a b=dyad a b:=rfl

variable {I:Type*} [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns222}
namespace TriangleNormal
variable (N:TriangleNormal (K:=K) F) (L:TwoTriangleLabeling F)

noncomputable def rawChart : M3Foundation.TwoTriangle.Chart K:=
  ⟨![(N.shearA0 L).x,(N.shearA1 L).x,(N.shearB0 L).x,(N.shearB1 L).x,
    (N.shearC0 L).x,(N.shearC1 L).x],0,0,0,0,0,0⟩


theorem knownU_ray (l:Fin 11) (h₀:l≠5) (h₁:l≠6):
    matRay (N.U L l) ((N.rawChart L).U l):=by
  fin_cases l
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.U,Cidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Cstation L 1).leftRay 0 _ (N.shearC1 L).row0
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.U,Cidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Cstation L 0).leftRay 0 _ (N.shearC0 L).row0
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.U,Cidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Cstation L 0).leftRay 1 _ (N.shearC0 L).row1
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.U,Bidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Bstation L 1).rightRay 1 _ (N.shearB1 L).col1
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.U,Cidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Cstation L 1).leftRay 1 _ (N.shearC1 L).row1
  · exact False.elim (h₀ rfl)
  · exact False.elim (h₁ rfl)
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.U,Bidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Bstation L 0).rightRay 2 _ (N.shearB0 L).col2
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.U,Bidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Bstation L 1).rightRay 2 _ (N.shearB1 L).col2
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.U,Cidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Cstation L 0).leftRay 2 _ (N.shearC0 L).row2
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.U,Cidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Cstation L 1).leftRay 2 _ (N.shearC1 L).row2

theorem knownV_ray (l:Fin 11) (h₀:l≠7) (h₁:l≠8):
    matRay (N.V L l) ((N.rawChart L).V l):=by
  fin_cases l
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.V,Aidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Astation L 0).leftRay 0 _ (N.shearA0 L).row0
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.V,Aidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Astation L 1).leftRay 0 _ (N.shearA1 L).row0
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.V,Aidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Astation L 0).leftRay 1 _ (N.shearA0 L).row1
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.V,Aidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Astation L 1).leftRay 1 _ (N.shearA1 L).row1
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.V,Cidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Cstation L 1).rightRay 1 _ (N.shearC1 L).col1
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.V,Aidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Astation L 0).leftRay 2 _ (N.shearA0 L).row2
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.V,Aidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Astation L 1).leftRay 2 _ (N.shearA1 L).row2
  · exact False.elim (h₀ rfl)
  · exact False.elim (h₁ rfl)
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.V,Cidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Cstation L 0).rightRay 2 _ (N.shearC0 L).col2
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.V,Cidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Cstation L 1).rightRay 2 _ (N.shearC1 L).col2

theorem knownW_ray (l:Fin 11) (h₀:l≠9) (h₁:l≠10):
    matRay (N.W L l) ((N.rawChart L).W l):=by
  fin_cases l
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.W,Bidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Bstation L 1).leftRay 0 _ (N.shearB1 L).row0
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.W,Bidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Bstation L 0).leftRay 0 _ (N.shearB0 L).row0
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.W,Aidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Astation L 0).rightRay 1 _ (N.shearA0 L).col1
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.W,Bidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Bstation L 1).leftRay 1 _ (N.shearB1 L).row1
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.W,Bidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Bstation L 0).leftRay 1 _ (N.shearB0 L).row1
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.W,Aidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Astation L 0).rightRay 2 _ (N.shearA0 L).col2
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.W,Aidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Astation L 1).rightRay 2 _ (N.shearA1 L).col2
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.W,Bidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Bstation L 0).leftRay 2 _ (N.shearB0 L).row2
  · simpa [rawChart,M3Foundation.TwoTriangle.Chart.W,Bidx,flip2,
      rawDyad_eq,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,
      M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh] using
      (N.Bstation L 1).leftRay 2 _ (N.shearB1 L).row2
  · exact False.elim (h₀ rfl)
  · exact False.elim (h₁ rfl)

end TriangleNormal
#print axioms TriangleNormal.knownU_ray
#print axioms TriangleNormal.knownV_ray
#print axioms TriangleNormal.knownW_ray
end M3TwoTriangle
