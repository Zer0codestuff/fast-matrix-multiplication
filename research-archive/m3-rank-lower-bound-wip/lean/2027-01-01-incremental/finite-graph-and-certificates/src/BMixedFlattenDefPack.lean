import BMixedSlicePack


/- SOURCE R09MixedFlattenDef.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
def mixedSFlatten (q r:K) (t:Fin 3):Matrix (Fin 6) (Fin 3×Fin 6) K:=stackSlice (mixedSliceAt q r t) (fun a:Fin 3=>e6 (Fin.castAdd 3 a))
def mixedUFlattenA (q r:K):Matrix (Fin 6) (Fin 2×Fin 6) K:=stackSlice (mixedSliceA q r) (fun a:Fin 2=>e6 (Fin.castAdd 4 a))
def mixedUFlattenB (q r:K):Matrix (Fin 6) (Fin 2×Fin 6) K:=stackSlice (mixedSliceB q r) (fun a:Fin 2=>e6 ((Fin.castAdd 4 a)+1))
def mixedLpBasis (r:K):Fin 2→Test6 K:=![![1,0,0,-(r-1),0,0],![0,1,0,0,-(r-1),0]]
def mixedLpFlatten (q r:K):Matrix (Fin 6) (Fin 2×Fin 6) K:=stackSlice (mixedSliceC r q) (mixedLpBasis r)
end M3Graph.R09Loc
