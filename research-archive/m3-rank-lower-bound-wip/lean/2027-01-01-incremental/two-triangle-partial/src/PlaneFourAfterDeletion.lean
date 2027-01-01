import CriticalMaskSets
import DualMatroidRestriction
import NativeFourProportional

/-! A native four-dimensional A-family has a fixed physical rowplane.
After deleting an independent basis of the irrelevant projection in the
opposite held bank, eleven or fewer labels cannot suffice: either its
column aggregate is full (strict f4), or the other held bank is then a
literal physical plane on at least eleven original labels. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

 theorem plane_four_after_deletion_impossible {T:TTape} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (G:Finset I) (E:Submodule K (Mat3 K)) (hE:supported T G E)
    (h4:Module.finrank K E=4)
    (hrow:∀C∈E,leftApply (![0,0,1]:Vec3 K) C.transpose=0)
    (hmodes:Module.finrank K (colAggregate E)=3∨∀C∈E,leftApply (![0,0,1]:Vec3 K) C=0)
    (hbudget:G.card≤11+Module.finrank K
      (labelSpan (K:=K) (fun i=>leftApply (![0,0,1]:Vec3 K) (T.V i).transpose) G)):False:=by
  classical
  let tr:=Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K
  let E':=E.map tr.toLinearMap
  let S:=T.reverse.rotate
  let π:Mat3 K→ₗ[K]Vec3 K:=leftApply (![0,0,1]:Vec3 K)
  have he':supported S G E':=by
    rintro C ⟨A,hA,rfl⟩ i hi
    change T.reverse.rotate.gamma A.transpose i=0
    rw [transpose_gamma]
    exact hE A hA i hi
  obtain ⟨Z,hZG,hli,hspan⟩:=M3NoConic.literal_basis_subset (K:=K) (fun i=>π (S.U i)) G
  have hcard:=finrank_span_eq_card hli
  change Module.finrank K (labelSpan (K:=K) (fun i=>π (S.U i)) Z)=Fintype.card {i // i∈Z} at hcard
  rw [hspan,Fintype.card_coe] at hcard
  have hc:=hcard.symm
  have hfix:∀C∈E',∀B:Mat3 K,π (C*B)=0:=by
    rintro C ⟨A,hA,rfl⟩ B
    change leftApply (![0,0,1]:Vec3 K) (A.transpose*B)=0
    have hz:Matrix.vecMul (![0,0,1]:Vec3 K) A.transpose=0:=by rw [←leftApply_eq_vecMul];exact hrow A hA
    rw [leftApply_eq_vecMul,←Matrix.vecMul_vecMul,hz,Matrix.zero_vecMul]
  obtain ⟨S',hS',hs',hret⟩:=M3NoConic.graph_delete_projected_basis h.reverse.rotate E' G Z he' π hfix hli
  let T':=S'.reverse.rotate
  let G':=(G\Z).map (Function.Embedding.inl : I↪Sum I (Fin 3×Fin 3×Fin 3))
  have hs:supported T' G' E:=by
    intro C hC j hj
    have hh:=hs' C.transpose (show C.transpose∈E' from ⟨C,hC,rfl⟩) j hj
    have hh':T'.gamma C.transpose.transpose j=S'.gamma C.transpose j:=transpose_gamma S' C.transpose j
    rw [Matrix.transpose_transpose] at hh'
    rw [hh',hh]
  have hG':G'.card=G.card-Z.card:=by simp [G',Finset.card_sdiff,Finset.inter_eq_left.mpr hZG]
  have hbound:G'.card≤11:=by
    change Z.card=Module.finrank K (labelSpan (K:=K) (fun i=>leftApply (![0,0,1]:Vec3 K) (T.V i).transpose) G) at hc
    omega
  rcases hmodes with hf|hp
  · have hm:=native_four_strict_colaggregate hS'.reverse.rotate (by decide) (by decide) (by decide) G' E hs h4 hf
    omega
  · have hm:=native_four hS'.reverse.rotate (by decide) (by decide) (by decide) G' E hs h4
    have hG11:G'.card=11:=by omega
    have hh:=native_four_U_annihilator hS'.reverse.rotate (by decide) (by decide) (by decide) G' hG11 E hs h4 _ hp
    have hmem:∀i∈G\Z,T.U i∈columnBank (rowPlane2 (K:=K)):=by
      intro i hi'
      have hiZ: i∉Z:=(Finset.mem_sdiff.mp hi').2
      have hh':leftApply (![0,0,1]:Vec3 K) (T'.U (Sum.inl i))=0:=hh _ (Finset.mem_map.mpr ⟨i,hi',rfl⟩)
      have he:T'.U (Sum.inl i)=T.U i:=by
        change (S'.V (Sum.inl i)).transpose=T.U i
        rw [hret i hiZ]
        change (T.U i).transpose.transpose=T.U i
        exact Matrix.transpose_transpose _
      rw [he] at hh'
      intro j
      apply (rowPlane2_mem _).mpr
      simpa [leftApply_eq_vecMul,Matrix.vecMul,dotProduct,Fin.sum_univ_succ] using congrFun hh' j
    have hcap:=exact_plane_capacity8 h hi _ rowPlane2_rank (G\Z) hmem
    have h11':(G\Z).card=11:=by simpa [G'] using hG11
    omega

#print axioms plane_four_after_deletion_impossible
end M3TwoTriangle
