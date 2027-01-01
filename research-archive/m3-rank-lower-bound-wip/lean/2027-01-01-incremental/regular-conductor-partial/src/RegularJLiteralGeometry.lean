import RegularJNoZeroLiteral
import RegularPartialCount
/-! Geometry of the common-zero bank after excluding zero literal
D generators: exactly three labels, literal W rank three, one
nonzero projected W direction, and the pure intersection exactly
k⊗ann a. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def pureStationPlane (a k:Fin 3→K):Submodule K (Matrix (Fin 3) (Fin 3) K):=
  (dotLin a).ker.map (pureOuterRow k)

theorem pureStationPlane_finrank (a k:Fin 3→K) (ha:a≠0) (hk:k≠0):
    Module.finrank K (pureStationPlane a k)=2:=by
  unfold pureStationPlane
  rw [←(Submodule.equivMapOfInjective (pureOuterRow k) (outer_left_injective k hk) (dotLin a).ker).finrank_eq,
    dotLin_kernel_finrank_two a ha]

theorem pureStationPlane_drop_zero (a k:Fin 3→K) (axes:Fin 2→Fin 3) (haxes:∀ j,k (axes j)=0):
    pureStationPlane a k≤(dropResponseRows axes).ker:=by
  rintro _ ⟨r,hr,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext p
  change k (axes p.1)*r p.2=0
  rw [haxes,zero_mul]

theorem q5_literal_J_geometry
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G J:Finset I) (hJG:J⊆G) (hJ:J.card≤3)
    (hJnon:J.Nonempty) (a k:Fin 3→K) (ha:a≠0) (hk:k≠0)
    (axes:Fin 2→Fin 3) (haxes:∀ j,k (axes j)=0)
    (hplane:∀ v:(dotLin a).ker,Matrix.vecMulVec k v.val∈labelSpan (K:=K) T.W J)
    (hnozero:∀ i:J,literalDMap T G axes k (Pi.single (⟨i.val,hJG i.property⟩:G) 1)≠0) :
    let X:=labelSpan (K:=K) T.W J
    J.card=3∧Module.finrank K X=3∧Module.finrank K (X.map (dropResponseRows axes))=1∧
      X⊓(dropResponseRows axes).ker=pureStationPlane a k∧
        (∀ i:J,dropResponseRows axes (T.W i.val)≠0∧(T.V i.val).mulVec k≠0) :=by
  classical
  let X:=labelSpan (K:=K) T.W J
  let D:=dropResponseRows (K:=K) axes
  let Y:=pureStationPlane a k
  have hNZ(i:J):D (T.W i.val)≠0∧(T.V i.val).mulVec k≠0:=by
    let iG:G:=⟨i.val,hJG i.property⟩
    have he:literalDMap T G axes k (Pi.single iG 1)=Matrix.vecMulVec (D (T.W i.val)) ((T.V i.val).mulVec k):=by
      change (∑ j:G,((Pi.single iG (1:K):G→K) j)•Matrix.vecMulVec (dropResponseRows axes (T.W j.val)) ((T.V j.val).mulVec k))=_
      simp [Pi.single_apply,ite_smul,iG,D]
    have hne:=hnozero i
    rw [he] at hne
    exact ⟨fun hz=>hne (by rw [hz,Matrix.zero_vecMulVec]),fun hz=>hne (by rw [hz,Matrix.vecMulVec_zero])⟩
  have hY:Module.finrank K Y=2:=pureStationPlane_finrank a k ha hk
  have hle:Y≤X⊓D.ker:=by
    apply le_inf
    · rintro _ ⟨r,hr,rfl⟩
      exact hplane ⟨r,hr⟩
    · exact pureStationPlane_drop_zero a k axes haxes
  have hdimX:Module.finrank K X≤J.card:=by
    have hh:=finrank_range_le_card (R:=K) (fun j:J=>T.W j.val)
    rwa [Fintype.card_coe] at hh
  have hDimKer:=Submodule.finrank_mono hle
  rw [hY] at hDimKer
  have hRne:X.map D≠⊥:=by
    obtain ⟨i,hi⟩:=hJnon
    intro hz
    have he:D (T.W i)∈X.map D:=⟨T.W i,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩,rfl⟩
    rw [hz,Submodule.mem_bot] at he
    exact (hNZ ⟨i,hi⟩).1 he
  have hR0:0<Module.finrank K (X.map D):=Nat.pos_of_ne_zero (fun he=>hRne (Submodule.finrank_eq_zero.mp he))
  have hh:=finrank_map_inf_ker X D
  have hJ3:J.card=3:=by omega
  have hX:Module.finrank K X=3:=by omega
  have hRange:Module.finrank K (X.map D)=1:=by omega
  have hYeq:X⊓D.ker=Y:=(Submodule.eq_of_le_of_finrank_le hle (by rw [hY];omega)).symm
  exact ⟨hJ3,hX,hRange,hYeq,hNZ⟩

#print axioms q5_literal_J_geometry
end M3Atoms
