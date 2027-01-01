import SymmetrizedBlockRank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Exact rank of a pair block with an invariant physical input/output
line and surjective bottom block. This is shared by the t2 e2 d2
stationary and d1 regular binary branches. -/
noncomputable section
namespace M3Integration
open M3Foundation Module
variable {K V S W:Type*} [Field K]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup S] [Module K S] [FiniteDimensional K S]
variable [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem rank_comp_add_kernel_in_range
    (f:V→ₗ[K]S) (q:S→ₗ[K]W) (h:q.ker≤f.range) :
    Module.finrank K (q.comp f).range+Module.finrank K q.ker=Module.finrank K f.range := by
  let g:f.range→ₗ[K]W:=q.domRestrict f.range
  have hr:g.range=(q.comp f).range := by
    rw [LinearMap.range_domRestrict,LinearMap.range_comp]
  let e:g.ker≃ₗ[K]q.ker :=
    { toFun := fun x=>⟨x.val.val,x.property⟩
      invFun := fun x=>⟨⟨x.val,h x.property⟩,x.property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  have hd:=g.finrank_range_add_finrank_ker
  rw [hr,e.finrank_eq] at hd
  exact hd

def prodQuotientMap (X:Submodule K V) : (V×V)→ₗ[K]((V⧸X)×(V⧸X)) :=
  X.mkQ.prodMap X.mkQ

theorem prodQuotientMap_surjective (X:Submodule K V) :
    Function.Surjective (prodQuotientMap X) := by
  intro z
  obtain ⟨x,hx⟩:=Submodule.mkQ_surjective X z.1
  obtain ⟨y,hy⟩:=Submodule.mkQ_surjective X z.2
  exact ⟨(x,y),Prod.ext hx hy⟩

theorem prodQuotientMap_ker (X:Submodule K V) : (prodQuotientMap X).ker=X.prod X := by
  ext z
  change (X.mkQ z.1,X.mkQ z.2)=(0,0) ↔ z.1∈X∧z.2∈X
  constructor
  · intro h
    have h1:z.1∈X.mkQ.ker:=congrArg Prod.fst h
    have h2:z.2∈X.mkQ.ker:=congrArg Prod.snd h
    rw [Submodule.ker_mkQ] at h1 h2
    exact ⟨h1,h2⟩
  · rintro ⟨h1,h2⟩
    have h1':z.1∈X.mkQ.ker:=by rwa [Submodule.ker_mkQ]
    have h2':z.2∈X.mkQ.ker:=by rwa [Submodule.ker_mkQ]
    exact Prod.ext h1' h2'

theorem mixedPairBlock_quotient_commutes (A B C D:V→ₗ[K]S)
    (X:Submodule K V) (Y:Submodule K S)
    (hA:X≤Y.comap A) (hB:X≤Y.comap B) (hC:X≤Y.comap C) (hD:X≤Y.comap D) :
    (prodQuotientMap Y).comp (mixedPairBlock A B C D)=
      (mixedPairBlock (X.mapQ Y A hA) (X.mapQ Y B hB) (X.mapQ Y C hC) (X.mapQ Y D hD)).comp
        (prodQuotientMap X) := by
  apply LinearMap.ext
  intro z
  apply Prod.ext
  · change Y.mkQ (A z.1+B z.2)=X.mapQ Y A hA (X.mkQ z.1)+X.mapQ Y B hB (X.mkQ z.2)
    rw [map_add]
    rfl
  · change Y.mkQ (C z.1+D z.2)=X.mapQ Y C hC (X.mkQ z.1)+X.mapQ Y D hD (X.mkQ z.2)
    rw [map_add]
    rfl

theorem mixedPairBlock_quotient_rank_add (A B C D:V→ₗ[K]S)
    (X:Submodule K V) (Y:Submodule K S)
    (hA:X≤Y.comap A) (hB:X≤Y.comap B) (hC:X≤Y.comap C) (hD:X≤Y.comap D)
    (hFull:Y.prod Y≤(mixedPairBlock A B C D).range) :
    Module.finrank K (mixedPairBlock A B C D).range=
      Module.finrank K (mixedPairBlock (X.mapQ Y A hA) (X.mapQ Y B hB) (X.mapQ Y C hC) (X.mapQ Y D hD)).range+
        2*Module.finrank K Y := by
  have hk:(prodQuotientMap Y).ker≤(mixedPairBlock A B C D).range:=by rw [prodQuotientMap_ker];exact hFull
  have hh:=rank_comp_add_kernel_in_range (mixedPairBlock A B C D) (prodQuotientMap Y) hk
  rw [prodQuotientMap_ker,(Submodule.prodEquiv Y Y).finrank_eq,Module.finrank_prod,
    mixedPairBlock_quotient_commutes A B C D X Y hA hB hC hD,
    LinearMap.range_comp,LinearMap.range_eq_top.mpr (prodQuotientMap_surjective X),Submodule.map_top] at hh
  omega

set_option pp.fullNames true
#print axioms rank_comp_add_kernel_in_range
#print axioms prodQuotientMap_surjective
#print axioms prodQuotientMap_ker
#print axioms mixedPairBlock_quotient_rank_add
end M3Integration
