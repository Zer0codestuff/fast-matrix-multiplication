import PlaneFiveRelation627
import KnownExtraGeometry730
/-! An exact-five plane has just the two literal projected W extras.
Their independence forces any exterior-solo selector to be a new atom. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K]

structure FiveData627 {S:Tape730 (K:=K)} (P:PlaneIncidence627 S) where
  q:Vec3 K
  j0:Fin 3
  k0:Fin 3
  hq:q j0≠0
  ht:P.t k0≠0
  hVX:S.V P.X=Matrix.vecMulVec q P.r
  O:Finset (Fin 21)
  hO:P.I5=P.Lmiss∪O
  hdis:Disjoint P.Lmiss O
  hWLI:LinearIndependent K (fun i:{j // j∈O}=>colProj730 P.t k0 (S.W i.val))

theorem FiveData627.noSelector {S:Tape730 (K:=K)} {P:PlaneIncidence627 S}
    (D:FiveData627 P) [IsAlgClosed K] (h:S.BrentExact) (he:P.I=P.I5)
    (q0 p0:Vec3 K) (hq0:q0≠0) (hp0:p0≠0) (hα:S.alpha (Matrix.vecMulVec q0 p0) P.X=1)
    (hs:∀i∉P.I,i≠P.X→S.alpha (Matrix.vecMulVec q0 p0) i=0):False:=by
  classical
  have hq:D.q≠0:=fun hz=>D.hq (congrFun hz D.j0)
  obtain ⟨p,hp,hx,hzero⟩:=normalize_exterior_selector730 h P.a P.r D.q
    P.ha P.hr hq P.I P.hplane P.X (P.hL.symm▸P.hX) D.hVX q0 p0 hq0 hp0 hα hs
  have hX:S.V P.X∈pointBank D.q:=by rw [D.hVX];exact pointBank_outer730 _ _
  have hsup:∀i∉insert P.X (P.Lmiss∪D.O),S.alpha (Matrix.vecMulVec D.q p) i=0:=by
    intro i hi
    apply hzero i
    · rw [he,D.hO]
      intro hm;exact hi (Finset.mem_insert_of_mem hm)
    · intro he;exact hi (he.symm▸Finset.mem_insert_self _ _)
  exact projected_known_outside_exclusion730 h D.q p P.t P.b D.j0 D.k0 P.Lmiss D.O P.X
    D.hdis D.hq hq hp hX hsup P.ht P.hb D.ht P.hmiss P.hmiss3 D.hWLI
    (P.selector_not_atom D.q p hq hp hx)

def extra1011_627:Fin 2→{j:Fin 21 // j∈({10,11}:Finset (Fin 21))}:=
  ![⟨10,by decide⟩,⟨11,by decide⟩]
def extra1012_627:Fin 2→{j:Fin 21 // j∈({10,12}:Finset (Fin 21))}:=
  ![⟨10,by decide⟩,⟨12,by decide⟩]

theorem projected1011_transfer627 (f:Fin 21→M3Low223.Mat3 (K:=K))
    (h:LinearIndependent K (![f 10,f 11]:Fin 2→M3Low223.Mat3 (K:=K))):
    LinearIndependent K (fun i:{j // j∈({10,11}:Finset (Fin 21))}=>f i.val):=by
  classical
  let e:=Equiv.ofBijective extra1011_627 (by decide)
  have he:(![f 10,f 11]:Fin 2→M3Low223.Mat3 (K:=K))=(fun i=>f i.val)∘e:=by
    funext j;fin_cases j <;>rfl
  have hh:=h.comp e.symm e.symm.injective
  convert hh using 1
  funext j
  rw [he,Function.comp_apply,Function.comp_apply,e.apply_symm_apply]

theorem projected1012_transfer627 (f:Fin 21→M3Low223.Mat3 (K:=K))
    (h:LinearIndependent K (![f 10,f 12]:Fin 2→M3Low223.Mat3 (K:=K))):
    LinearIndependent K (fun i:{j // j∈({10,12}:Finset (Fin 21))}=>f i.val):=by
  classical
  let e:=Equiv.ofBijective extra1012_627 (by decide)
  have he:(![f 10,f 12]:Fin 2→M3Low223.Mat3 (K:=K))=(fun i=>f i.val)∘e:=by
    funext j;fin_cases j <;>rfl
  have hh:=h.comp e.symm e.symm.injective
  convert hh using 1
  funext j
  rw [he,Function.comp_apply,Function.comp_apply,e.apply_symm_apply]

#print axioms FiveData627.noSelector
#print axioms projected1011_transfer627
#print axioms projected1012_transfer627
end M3Low627
