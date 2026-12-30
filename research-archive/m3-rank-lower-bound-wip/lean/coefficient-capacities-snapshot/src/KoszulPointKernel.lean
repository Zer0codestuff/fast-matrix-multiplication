import KoszulPointImage
/-! Decomposable point kernel in the native degree-two wedge operator,
with the consequent strictly positive primal split defect. -/
open scoped BigOperators Matrix Classical
namespace M3Native
open M3Foundation M3Conductor M3Pointcap M3SharpPlane
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S] [DecidableEq Q]

theorem wedgeTwoFive_zero_of_decomposable_plane {x a b : Fin 5→K}
    (h : x∈Submodule.span K ({a,b}:Set (Fin 5→K))) : wedgeTwoFive x (wedgeOneFive a b)=0 := by
  obtain ⟨c,d,hc⟩:=Submodule.mem_span_pair.mp h
  rw [← hc]
  funext t
  change (c*a (tLo t)+d*b (tLo t))*(a (tMid t)*b (tHi t)-a (tHi t)*b (tMid t))-
    (c*a (tMid t)+d*b (tMid t))*(a (tLo t)*b (tHi t)-a (tHi t)*b (tLo t))+
    (c*a (tHi t)+d*b (tHi t))*(a (tLo t)*b (tMid t)-a (tMid t)*b (tLo t))=0
  ring

theorem nativeKoszulFive_point_kernel
    (C : Fin 5→Matrix P S K) (a b : Fin 5→K) (t : S→K) (q : Q→K)
    (hL : ∀ p : P,(fun j=>(C j).mulVec t p)∈Submodule.span K ({a,b}:Set (Fin 5→K))) :
    nativeKoszulFive C (fun p=>wedgeOneFive a b p • Matrix.vecMulVec t q)=0 := by
  funext z
  ext p k
  have he := congrFun (wedgeTwoFive_zero_of_decomposable_plane (hL p)) z
  change (C (tLo z)).mulVec t p*wedgeOneFive a b (tMH z)-
    (C (tMid z)).mulVec t p*wedgeOneFive a b (tLH z)+
    (C (tHi z)).mulVec t p*wedgeOneFive a b (tLM z)=0 at he
  change (C (tLo z)*(wedgeOneFive a b (tMH z) • Matrix.vecMulVec t q)-
    C (tMid z)*(wedgeOneFive a b (tLH z) • Matrix.vecMulVec t q)+
    C (tHi z)*(wedgeOneFive a b (tLM z) • Matrix.vecMulVec t q)) p k=0
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  linear_combination q k * he

theorem nativeKoszulFive_point_defect_pos
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) (C : Fin 5→Matrix P S K) (G : Finset I)
    (a b : Fin 5→K) (hζ:wedgeOneFive a b≠0) (t : S→K) (ht:t≠0)
    (hL : ∀ p : P,(fun j=>(C j).mulVec t p)∈Submodule.span K ({a,b}:Set (Fin 5→K)))
    (hout : 9≤(G.filter (fun i=>coeffFive T C i∉Submodule.span K ({a,b}:Set (Fin 5→K)))).card) :
    1≤Module.finrank K ((nativeKoszulFive (Q:=Q) C).ker.map (nativeKoszulFive_F T C G)) := by
  obtain ⟨q,hq⟩:=koszul_point_image_nonzero h hp hq hs hr C G a b hζ t ht hout
  let x : Pair5→Matrix S Q K:=fun p=>wedgeOneFive a b p • Matrix.vecMulVec t q
  have hx : x∈(nativeKoszulFive C).ker := LinearMap.mem_ker.mpr (nativeKoszulFive_point_kernel C a b t q hL)
  have he : nativeKoszulFive_F T C G x∈(nativeKoszulFive C).ker.map (nativeKoszulFive_F T C G) :=
    ⟨x,hx,rfl⟩
  by_contra! hbad
  have hbot := Submodule.finrank_eq_zero.mp (by omega : Module.finrank K ((nativeKoszulFive (Q:=Q) C).ker.map (nativeKoszulFive_F T C G))=0)
  rw [hbot,Submodule.mem_bot] at he
  exact hq he

theorem nativeKoszulFive_point_rank_budget
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hs:Fintype.card S=3)
    (hr:Fintype.card I≤21) (C : Fin 5→Matrix P S K) (G : Finset I)
    (hz:∀ i∉G,∀ j,T.gamma (C j) i=0)
    (a b : Fin 5→K) (hζ:wedgeOneFive a b≠0) (t : S→K) (ht:t≠0)
    (hL : ∀ p : P,(fun j=>(C j).mulVec t p)∈Submodule.span K ({a,b}:Set (Fin 5→K)))
    (hout : 9≤(G.filter (fun i=>coeffFive T C i∉Submodule.span K ({a,b}:Set (Fin 5→K)))).card) :
    1+Module.finrank K (nativeKoszulFive (Q:=Q) C).range≤6*G.card := by
  have hp := nativeKoszulFive_point_defect_pos h hp hq hs hr C G a b hζ t ht hL hout
  have hb := nativeKoszulFive_two_kernel_budget h C G hz
  dsimp only at hb
  omega

#print axioms nativeKoszulFive_point_kernel
#print axioms nativeKoszulFive_point_rank_budget
end M3Native
