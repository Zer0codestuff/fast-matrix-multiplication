import BR09LiteralLinearPack
import BR09PolyCorePack


/- SOURCE R09LiteralResidualData.lean -/
namespace M3R09Linear
open scoped BigOperators
open M3Laurent
variable {K:Type*} [Field K] [M3R09Linear.LinearCertificate]

def unknownLabel (i:Fin 9):Fin 21:=Fin.natAdd 12 i

def residualValue (D:LiteralChart (K:=K) x) (a b c:Fin 6):K:=
  ∑i:Fin 9,D.bank 0 (unknownLabel i) (3+a.val)*
    D.bank 1 (unknownLabel i) (3+b.val)*D.bank 2 (unknownLabel i) (3+c.val)

def residualIndex (a b c:Fin 6):Nat:=18+36*a.val+6*b.val+c.val

def residualMetadataCheck (a b c:Fin 6):Bool:=
  let j:=residualIndex a b c
  match columnSpecs[j]? with
  | none=>false
  | some C=>C.owner==12 && C.uIdx==3+a.val && C.vIdx==3+b.val && C.wIdx==3+c.val

theorem residualMeta0:∀b c:Fin 6,residualMetadataCheck 0 b c=true:=by decide
theorem residualMeta1:∀b c:Fin 6,residualMetadataCheck 1 b c=true:=by decide
theorem residualMeta2:∀b c:Fin 6,residualMetadataCheck 2 b c=true:=by decide
theorem residualMeta3:∀b c:Fin 6,residualMetadataCheck 3 b c=true:=by decide
theorem residualMeta4:∀b c:Fin 6,residualMetadataCheck 4 b c=true:=by decide
theorem residualMeta5:∀b c:Fin 6,residualMetadataCheck 5 b c=true:=by decide
theorem residualMeta_all (a b c:Fin 6):residualMetadataCheck a b c=true:=by
  fin_cases a
  · exact residualMeta0 b c
  · exact residualMeta1 b c
  · exact residualMeta2 b c
  · exact residualMeta3 b c
  · exact residualMeta4 b c
  · exact residualMeta5 b c
theorem residualMetadata (a b c:Fin 6):
    ∃C:ColumnSpec,columnSpecs[residualIndex a b c]?=some C ∧
      C.owner=12∧C.uIdx=3+a.val∧C.vIdx=3+b.val∧C.wIdx=3+c.val:=by
  have h:=residualMeta_all a b c
  dsimp only [residualMetadataCheck] at h
  split at h
  · contradiction
  · rename_i C he
    exact ⟨C,he,by simpa [and_assoc] using h⟩

theorem residualValue_eq_actualZ (x:Fin 3→K) (D:LiteralChart x) (a b c:Fin 6):
    actualZ D (residualIndex a b c)=residualValue D a b c:=by
  classical
  obtain ⟨C,he,ho,hu,hv,hw⟩:=residualMetadata a b c
  have hj:residualIndex a b c<234:=by unfold residualIndex;omega
  have hn:residualIndex a b c≠234:=by omega
  rw [actualZ,if_neg hn,he]
  simp only [Option.map_some,Option.getD_some,columnScalar,ho,freeProduct,hu,hv,hw]
  rw [Fin.sum_univ_add (a:=12) (b:=9)]
  have he0 (i:Fin 12):labelSlot (Fin.castAdd 9 i)≠12:=by
    intro he
    have hh:=congrArg Fin.val he
    change min i.val 12=12 at hh
    omega
  have he1 (i:Fin 9):labelSlot (Fin.natAdd 12 i)=12:=by
    apply Fin.ext
    change min (12+i.val) 12=12
    omega
  simp [he0,he1,residualValue,unknownLabel]

end M3R09Linear

#print axioms M3R09Linear.residualValue_eq_actualZ
