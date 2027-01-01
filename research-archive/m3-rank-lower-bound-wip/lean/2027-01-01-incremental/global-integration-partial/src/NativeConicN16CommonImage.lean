import NativeAllLowN16CommonImage
import N16CommonImageResponse
import FrobNormalDimension
import FullSplitTwoFull

/-! Native count16 terminal once the enlarged normal bank has a
constant-rank-two common image plane. Literal defect rows annihilate
that plane's active responses, hence all five inactive U factors
are singular and the exact split rank bound fails. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem native_count16_commonImage_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (E E':Submodule K (MatThree K)) (he:Module.finrank K E=5) (he':Module.finrank K E'=7) (hEE':E≤E')
    (G:Finset I) (hG:G.card=16) (hE:supported T G E)
    (a b:I→Fin 3→K) (g:I→Fin n) (w:I→K) (t:Fin n→K)
    (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i))
    (hV:∀ i∈G,∀ q:Fin 3,Matrix.vecMulVec (a i) (fun s=>T.V i q s)∈E')
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (hCm:∀ k,C k∈E) (hCI:LinearIndependent K C)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2)
    (hImage:∀ X:MatThree K,X∈transposeE (frobNormalBank E')→X≠0→X.mulVecLin.range=H) : False := by
  exact native_allLow16_commonImage_impossible T hT hi E E' he he' hEE' G hG hE a b hU hV H hH hImage

set_option pp.fullNames true
#print axioms native_count16_commonImage_impossible
end M3Integration
