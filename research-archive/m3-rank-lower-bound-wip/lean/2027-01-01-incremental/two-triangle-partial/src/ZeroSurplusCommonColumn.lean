import PointBasisSaturation

/-! Native common-column zero-surplus obstruction. Two known literal
second factors outside the native support already occupy the
physical opposite plane. Exact survivor count six then forces six
first factors into one literal pointbank, contradicting cap3.
This handles both product-zero and the m=9 common-top branch and
also the final mirror contraction. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

noncomputable def outsideV (T:TTape) (R:Submodule K (Vec3 K)) (G:Finset I):Finset I:=by
  classical
  exact G.filter fun i=>T.V i∉rowOnlyBank (P:=Fin 3) R

theorem outsideV_sub (T:TTape) (R:Submodule K (Vec3 K)) (G:Finset I):outsideV T R G⊆G:=by
  classical
  exact Finset.filter_subset _ _

theorem rowPlane_outside_mass (T:TTape) (h:T.BrentExact) (hI:Fintype.card I≤21)
    (R:Submodule K (Vec3 K)) (hR:Module.finrank K R=2) (G L:Finset I)
    (hd:Disjoint G L) (hL:∀i∈L,T.V i∈rowOnlyBank (P:=Fin 3) R):
    G.card+L.card≤8+(outsideV T R G).card:=by
  classical
  let O:=outsideV T R G
  have hplane:∀i∈(G\O)∪L,T.reverse.rotate.U i∈columnBank R:=by
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · have hnot:i∉O:=(Finset.mem_sdiff.mp hi).2
      have hm:T.V i∈rowOnlyBank (P:=Fin 3) R:=by
        by_contra hn
        exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,hn⟩)
      exact hm
    · exact hL i hi
  have hcap:=exact_plane_capacity8 h.reverse.rotate hI R hR ((G\O)∪L) hplane
  have hd':Disjoint (G\O) L:=Finset.disjoint_of_subset_left Finset.sdiff_subset hd
  rw [Finset.card_union_of_disjoint hd',Finset.card_sdiff,Finset.inter_eq_left.mpr (outsideV_sub T R G)] at hcap
  change G.card-O.card+L.card≤8 at hcap
  have hle:=Finset.card_le_card (outsideV_sub T R G)
  change O.card≤G.card at hle
  change G.card+L.card≤8+O.card
  omega

theorem zero_surplus_common_column_general {Y:Type*} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    {T:TTape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G L:Finset I) (hL2:2≤L.card) (hd:Disjoint G L)
    (a:Vec3 K) (ha:a≠0) (π:Mat3 K→ₗ[K]Y) (hker:π.ker=pointBank (Q:=Fin 3) a)
    (R:Submodule K (Vec3 K)) (hR:Module.finrank K R=2)
    (hL:∀i∈L,T.V i∈rowOnlyBank (P:=Fin 3) R)
    (hs:supported T G (commonColSlice a R))
    (hsize:Module.finrank K (labelSpan (K:=K) (fun i=>π (T.U i)) G)+6=G.card):False:=by
  classical
  let u:I→Y:=fun i=>π (T.U i)
  let O:=outsideV T R G
  change Module.finrank K (labelSpan (K:=K) u G)+6=G.card at hsize
  have hO:O⊆G:=outsideV_sub T R G
  have hmass:=rowPlane_outside_mass T h hI R hR G L hd hL
  change G.card+L.card≤8+O.card at hmass
  have hq:Module.finrank K (labelSpan (K:=K) u G)≤O.card:=by
    change Module.finrank K (labelSpan (K:=K) u G)+6=G.card at hsize
    omega
  have hAll:∀Z,IsLiteralBasis (K:=K) u G Z→O⊆Z:=by
    intro Z hZ
    have hc:=literal_basis_card (K:=K) u G Z hZ
    have hπ:∀M∈pointBank (Q:=Fin 3) a,π M=0:=by
      intro M hM;apply LinearMap.mem_ker.mp;rwa [hker]
    have hb:=point_projected_native_budget_general h G Z a ha R hs π hπ hZ.2.1
    rw [hR,Finset.card_sdiff,Finset.inter_eq_left.mpr hZ.1] at hb
    have hZG:=Finset.card_le_card hZ.1
    change Module.finrank K (labelSpan (K:=K) (fun i=>(rowOnlyBank (P:=Fin 3) R).mkQ (T.V i)) (G\Z))+6≤G.card-Z.card at hb
    have h0:Module.finrank K (labelSpan (K:=K) (fun i=>(rowOnlyBank (P:=Fin 3) R).mkQ (T.V i)) (G\Z))=0:=by omega
    have hbot:labelSpan (K:=K) (fun i=>(rowOnlyBank (P:=Fin 3) R).mkQ (T.V i)) (G\Z)=⊥:=Submodule.finrank_eq_zero.mp h0
    intro i hi
    by_contra hin
    have hG:i∈G:=hO hi
    have hqmem:(rowOnlyBank (P:=Fin 3) R).mkQ (T.V i)∈labelSpan (K:=K) (fun i=>(rowOnlyBank (P:=Fin 3) R).mkQ (T.V i)) (G\Z):=
      Submodule.subset_span ⟨⟨i,Finset.mem_sdiff.mpr ⟨hG,hin⟩⟩,rfl⟩
    rw [hbot] at hqmem
    have hq0:(rowOnlyBank (P:=Fin 3) R).mkQ (T.V i)=0:=by simpa using hqmem
    exact (Finset.mem_filter.mp hi).2 ((Submodule.Quotient.mk_eq_zero _).mp hq0)
  obtain ⟨hc,hz⟩:=all_basis_contains_class (K:=K) u G O hO hq hAll
  have h6:(G\O).card=6:=by
    rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hO,hc]
    omega
  have hpoint:=exact_point_capacity3 h hI a ha (G\O) (by
    intro i hi
    rw [←hker]
    exact LinearMap.mem_ker.mpr (hz i hi))
  omega

theorem zero_surplus_common_column {T:TTape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G L:Finset I) (hL2:2≤L.card) (hd:Disjoint G L)
    (R:Submodule K (Vec3 K)) (hR:Module.finrank K R=2)
    (hL:∀i∈L,T.V i∈rowOnlyBank (P:=Fin 3) R)
    (hs:supported T G (commonColSlice (![0,0,1]:Vec3 K) R))
    (hsize:Module.finrank K (labelSpan (K:=K) (fun i=>topTwoRows (T.U i)) G)+6=G.card):False:=
  zero_surplus_common_column_general h hI G L hL2 hd (![0,0,1]:Vec3 K) e2_ne_vec topTwoRows topTwoRows_ker R hR hL hs hsize

#print axioms rowPlane_outside_mass
#print axioms zero_surplus_common_column_general
#print axioms zero_surplus_common_column
end M3TwoTriangle
