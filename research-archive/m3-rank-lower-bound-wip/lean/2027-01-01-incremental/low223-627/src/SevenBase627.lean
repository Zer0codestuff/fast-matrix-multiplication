import SevenSetCards627
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]


namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E)

theorem hMixed_alpha:S.alpha Q.test Q.M.l≠0:=by
  intro hz;apply Q.hl
  change S.alpha Q.test Q.M.l•colProj730 D.q D.j0 (S.V Q.M.l)=0
  rw [hz,zero_smul]

theorem hxG:P.X∈Q.G:=by
  classical
  simp only [G,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  change S.alpha Q.test P.X ≠ 0
  rw [show S.alpha Q.test P.X=1 from Q.hx]; exact one_ne_zero

theorem hlG:Q.M.l∈Q.G:=by
  classical
  simp only [G,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  change S.alpha Q.test Q.M.l≠0
  exact Q.hMixed_alpha

end SevenBase627
#print axioms SevenBase627.hMixed_alpha
end M3Low627
