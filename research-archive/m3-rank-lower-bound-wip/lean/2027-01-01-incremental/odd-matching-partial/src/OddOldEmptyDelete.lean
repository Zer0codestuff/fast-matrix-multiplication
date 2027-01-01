import OddOldEmptyData
import NativeFourProportional

/-! Delete a full independent set of central W row quotient pivots
from the nonempty complement. The exact augmented tape retains the
native four-test space, whose full row aggregate forces at least
twelve terms. Thus e+d≤5, without a lower bound on a projected tape. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oldGammaSpan666 (T:Tape):Submodule K V:=
  Submodule.span K (Set.range fun i:{i // i∈oldNonempty666 T}=>wRow T (basisE 2) i.val)

theorem old_nonempty_card666 (T:Tape):(oldNonempty666 T).card+(oldEmpty666 T).card=9:=by
  have he:oldEmpty666 T⊆oddUnknown666:=Finset.filter_subset _ _
  rw [oldNonempty666,Finset.card_sdiff_of_subset he,oddUnknown_card666]
  have hh:=Finset.card_le_card he
  rw [oddUnknown_card666] at hh
  omega

theorem old_gamma_rank_bounds666 (R:NormalOdd666 K) (D:OddSixAxes666 R):
    1≤Module.finrank K (oldGammaSpan666 R.T)∧Module.finrank K (oldGammaSpan666 R.T)≤3:=by
  classical
  have he:=oldEmpty_literal_cap666 R D
  have hm:=old_nonempty_card666 R.T
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega : 0<(oldNonempty666 R.T).card)
  have hN:i∈oddUnknown666:=(Finset.mem_sdiff.mp hi).1
  have hγ:wRow R.T (basisE 2) i≠0:=by
    intro hz
    exact Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oddBunion) hN ((D.Wrow i).mp hz)
  have hmem:wRow R.T (basisE 2) i∈oldGammaSpan666 R.T:=Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have hlow:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
  rw [finrank_span_singleton hγ] at hlow
  have hup:=Submodule.finrank_le (oldGammaSpan666 R.T)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hup
  exact ⟨hlow,hup⟩

set_option maxHeartbeats 1300000 in
theorem old_empty_plus_gamma_le_five666 (R:NormalOdd666 K) (D:OddSixAxes666 R):
    (oldEmpty666 R.T).card+Module.finrank K (oldGammaSpan666 R.T)≤5:=by
  classical
  let T:=R.T
  let E:=oldEmptyTests666 (K:=K)
  let H:=oldEmpty666 T∪oldA_nonB666
  let G:=Finset.univ\H
  let f:{i // i∈oldNonempty666 T}→V:=fun i=>wRow T (basisE 2) i.val
  let D0:=oldGammaSpan666 T
  obtain ⟨s,hs,hd,_,hli⟩:=Submodule.exists_finset_span_eq_linearIndepOn K (Set.range f)
  have hc:Fintype.card ↥s=Module.finrank K D0:=by
    rw [Fintype.card_coe]
    exact hd
  have hrep(x:s):∃i:{i // i∈oldNonempty666 T},f i=x.val:=hs x.property
  choose e he using hrep
  let l:s→Fin 21:=fun x=>(e x).val
  have hlinj:Function.Injective l:=by
    intro x y heq
    apply Subtype.ext
    rw [←he x,←he y,show e x=e y from Subtype.ext heq]
  let L:=Finset.univ.image l
  have hLc:L.card=Module.finrank K D0:=by
    rw [show L=Finset.univ.image l from rfl,Finset.card_image_of_injective _ hlinj,Finset.card_univ,hc]
  have hLsub:L⊆G:=by
    intro i hi
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hi
    have hh:(l x)∈oldNonempty666 T:=(e x).property
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hbad
    rcases Finset.mem_union.mp hbad with hE|hA
    · exact (Finset.mem_sdiff.mp hh).2 hE
    · exact Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oldA_nonB666)
        (Finset.mem_sdiff.mp hh).1 hA
  have hLI:LinearIndependent K (fun x:s=>leftApply (basisE 2) (T.W (l x))):=by
    have hh:(fun x:s=>leftApply (basisE 2) (T.W (l x)))=Subtype.val:=by
      funext x
      simpa [f,l,leftApply_eq_vecMul,wRow] using he x
    rw [hh]
    exact hli
  obtain ⟨g,hg⟩:=M3Foundation.linear_interpolate hLI (fun x:s=>T.W (l x))
  have hsupp:supported T.rotate.rotate G E:=by
    intro B hB i hi
    have hh:i∈H:=by simpa [G] using hi
    exact oldEmptyTests_beta_zero666 R D i hh B hB
  have hplane:∀B∈E,leftApply (basisE 2) B=0:=oldEmptyTests_plane666
  obtain ⟨T',hT',hE',_⟩:=graphWDeletion_native_test R.exact (basisE 2) g G L E hsupp hplane (by
    intro i hi
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hi
    exact hg x)
  let G':=(G\L).map (Function.Embedding.inl : Fin 21↪Sum (Fin 21) (Fin 3×Fin 3))
  let tr: M→ₗ[K]M:=(Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  let E':=E.map tr
  let T'':=T'.rotate.rotate.reverse.rotate
  have hT'':T''.BrentExact:=hT'.rotate.rotate.reverse.rotate
  have he':supported T'' G' E':=by
    rintro B ⟨C,hC,rfl⟩ i hi
    change T'.rotate.rotate.reverse.rotate.gamma C.transpose i=0
    rw [transpose_gamma]
    exact hE' C hC i hi
  have hd4:Module.finrank K E'=4:=by
    rw [←(Submodule.equivMapOfInjective tr (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective E).finrank_eq]
    exact oldEmptyTests_rank666
  have hcol:Module.finrank K (colAggregate E')=3:=oldEmptyTests_full_row666
  have hlow:=native_four_strict_colaggregate hT'' (by simp) (by simp) (by simp) G' E' he' hd4 hcol
  have hdis:Disjoint (oldEmpty666 T) oldA_nonB666:=Finset.disjoint_left.mpr
    (fun i hi hj=>Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oldA_nonB666) (Finset.mem_filter.mp hi).1 hj)
  have hc:oldA_nonB666.card=4:=by decide
  have hH:H.card=(oldEmpty666 T).card+4:=by rw [show H=oldEmpty666 T∪oldA_nonB666 from rfl,Finset.card_union_of_disjoint hdis,hc]
  have hGc:G.card=21-H.card:=by simp [G,Finset.card_sdiff]
  have hG'c:G'.card=G.card-L.card:=by rw [Finset.card_map,Finset.card_sdiff_of_subset hLsub]
  rw [hG'c,hGc,hH,hLc] at hlow
  change 12≤21-((oldEmpty666 R.T).card+4)-Module.finrank K (oldGammaSpan666 R.T) at hlow
  omega

#print axioms old_gamma_rank_bounds666
#print axioms old_empty_plus_gamma_le_five666
end M3Odd222
