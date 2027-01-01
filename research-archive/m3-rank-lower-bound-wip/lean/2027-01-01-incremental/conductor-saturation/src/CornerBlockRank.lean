import CommutingBlockKernel
/-! Native 2×2 block matrix with one zero corner and opposite
invertible off-diagonal entry: exact rank survives block transpose.
This is generic linear algebra with no commutativity premise. -/
namespace M3Foundation
open Module
variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem pairBlock_corner_rank (A B C:Module.End K V) (hB:Function.Bijective B) :
    Module.finrank K (pairBlock A B C 0).range=Module.finrank K V+Module.finrank K C.range ∧
    Module.finrank K (pairBlock A C B 0).range=Module.finrank K V+Module.finrank K C.range := by
  let F:=pairBlock A B C 0
  let H:=pairBlock A C B 0
  have he:F.range=(⊤:Submodule K V).prod C.range:=by
    apply le_antisymm
    · rintro w ⟨⟨x,y⟩,rfl⟩
      change A x+B y∈(⊤:Submodule K V)∧C x+0∈C.range
      exact ⟨Submodule.mem_top,by rw [add_zero];exact ⟨_,rfl⟩⟩
    · rintro ⟨x,y⟩ ⟨hx,hy⟩
      obtain ⟨u,rfl⟩:=hy
      obtain ⟨v,hv⟩:=hB.surjective (x-A u)
      refine ⟨(u,v),?_⟩
      apply Prod.ext
      · change A u+B v=x
        rw [hv]
        abel
      · change C u+0=C u
        exact add_zero _
  have hf:Module.finrank K F.range=Module.finrank K V+Module.finrank K C.range:=by
    rw [he,(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,finrank_top]
  have hk:H.ker=(⊥:Submodule K V).prod C.ker:=by
    ext x
    rcases x with ⟨u,v⟩
    constructor
    · intro h
      have hh:H (u,v)=0:=h
      have hB0:B u=0:=by
        have h':=congrArg Prod.snd hh
        change B u+0=0 at h'
        rwa [add_zero] at h'
      have hu:=hB.injective (hB0.trans B.map_zero.symm)
      refine ⟨hu,?_⟩
      have hh':=congrArg Prod.fst hh
      change A u+C v=0 at hh'
      rw [hu,map_zero,zero_add] at hh'
      exact hh'
    · rintro ⟨hu,hv⟩
      change u=0 at hu
      change C v=0 at hv
      apply LinearMap.mem_ker.mpr
      change (A u+C v,B u+0)=(0,0)
      simp [hu,hv]
  have hHd:=LinearMap.finrank_range_add_finrank_ker H
  rw [hk,(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,finrank_bot,zero_add,Module.finrank_prod] at hHd
  have hCd:=LinearMap.finrank_range_add_finrank_ker C
  refine ⟨hf,?_⟩
  change Module.finrank K H.range=Module.finrank K V+Module.finrank K C.range
  omega

#print axioms pairBlock_corner_rank
end M3Foundation
