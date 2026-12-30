import NativeKoszulFiveTape
import KoszulDecomposable
import SharpPlane
import DoubleBankTape
/-! A decomposable kernel tensor with fixed physical second direction
has a nonzero split image whenever nine literal coefficients fall outside
its two-dimensional wedge kernel. This is the native point guard. -/
open scoped BigOperators Matrix Classical
namespace M3Native
open M3Foundation M3Conductor M3Pointcap M3SharpPlane
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S] [DecidableEq Q]

theorem koszul_point_image_nonzero
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) (C : Fin 5→Matrix P S K) (G : Finset I)
    (a b : Fin 5→K) (hζ:wedgeOneFive a b≠0) (t : S→K) (ht:t≠0)
    (hout : 9≤(G.filter (fun i=>coeffFive T C i∉Submodule.span K ({a,b}:Set (Fin 5→K)))).card) :
    ∃ q : Q→K, nativeKoszulFive_F T C G (fun p=>wedgeOneFive a b p • Matrix.vecMulVec t q)≠0 := by
  classical
  by_contra! hzero
  let J := G.filter (fun i=>coeffFive T C i∉Submodule.span K ({a,b}:Set (Fin 5→K)))
  change 9≤J.card at hout
  have hkill (i:I) (hi:i∈J) : (T.V i).mulVec t=0 := by
    have hiG: i∈G := (Finset.mem_filter.mp hi).1
    have hwi : wedgeTwoFive (coeffFive T C i) (wedgeOneFive a b)≠0 := by
      intro he
      exact (Finset.mem_filter.mp hi).2 (wedgeTwoFive_in_decomposable_plane hζ he)
    funext q
    have he := congrArg (fun x : KoszulMiddle T C G=>(x ⟨i,hiG⟩).val)
      (hzero (Pi.single q (1:K)))
    change wedgeTwoFive (coeffFive T C i)
      (betaFive T i (fun p=>wedgeOneFive a b p • Matrix.vecMulVec t (Pi.single q 1)))=0 at he
    have hb : betaFive T i (fun p=>wedgeOneFive a b p • Matrix.vecMulVec t (Pi.single q 1))=
      (T.V i).mulVec t q • wedgeOneFive a b := by
      funext p
      change T.beta (wedgeOneFive a b p • Matrix.vecMulVec t (Pi.single q 1)) i=
        (T.V i).mulVec t q*wedgeOneFive a b p
      have hh := congrFun (T.betaLin.map_smul (wedgeOneFive a b p) (Matrix.vecMulVec t (Pi.single q 1))) i
      change T.beta (wedgeOneFive a b p • Matrix.vecMulVec t (Pi.single q 1)) i=
        wedgeOneFive a b p*T.beta (Matrix.vecMulVec t (Pi.single q 1)) i at hh
      rw [beta_outer_single] at hh
      simpa [mul_comm] using hh
    rw [hb,map_smul] at he
    exact (smul_eq_zero.mp he).resolve_right hwi
  let H := (dotLin t).ker
  have hH2 : Module.finrank K H=2 := by
    have hh:=nonzeroForm_ker_finrank (dotLin t) (fun hz=>ht (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card,hs] at hh
    change Module.finrank K H+1=3 at hh
    omega
  have hplane : planeGroup T.reverse.rotate H J := by
    intro i hi q
    apply LinearMap.mem_ker.mpr
    change dotProduct t (fun s=>T.V i q s)=0
    rw [dotProduct_comm]
    exact congrFun (hkill i hi) q
  have h8 := sharp_plane8 h.reverse.rotate hs hq hp hr H hH2 J hplane
  exact (by omega : False)

#print axioms koszul_point_image_nonzero
end M3Native
