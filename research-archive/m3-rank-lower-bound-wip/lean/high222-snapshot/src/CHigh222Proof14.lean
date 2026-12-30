import CHigh222Proof08
import CapacityIntegration
import TapeOperations

/-! Canonical source body: HighPairExchange -/

/-! A proportional V pair outside a saturated literal U columnplane
admits an exact exchange making one more U label lie in that plane.
No station maximality or preservation is needed. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem minimal_V_nonzero (T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)) (h:T.IsMinimal) (i:I):T.V i≠0:=by
  intro hz
  apply h.no_zero_product i
  intro p q q' s s' p'
  simp [hz]

theorem pair_exchange_plane9 {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (p:Fin 3→K) (hp:p≠0) (I₀:Finset I) (h8:I₀.card=8)
    (hplane:∀i∈I₀,leftApply p (T.U i)=0)
    (i j:I) (hne:i≠j) (hj:j∉I₀) (c lam:K)
    (hV:T.V j=c • T.V i) (hU:leftApply p (T.U j)=lam • leftApply p (T.U i)):
    False:=by
  classical
  have hc:c≠0:=by intro he;apply minimal_V_nonzero T h j;rw [hV,he,zero_smul]
  let w:I→K:=fun k=>(if k=i then -lam else 0)+(if k=j then c⁻¹ else 0)
  let X:=T.U j-lam • T.U i
  let Y:=T.V i
  have hwj:w j=c⁻¹:=by simp [w,hne,Ne.symm hne]
  have hwi:w i= -lam:=by simp [w,hne]
  have hpair:∀p q q' s,∑ k:I,w k*(T.U k p q*T.V k q' s)=X p q*Y q' s:=by
    intro p q q' s
    simp only [w,add_mul,Finset.sum_add_distrib,ite_mul]
    simp
    rw [hV]
    simp [X,Y,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    field_simp [hc] <;>ring
  let S:=T.exchange j w X Y
  have hS:S.BrentExact:=h.1.exchange j w X Y (by rw [hwj];exact inv_ne_zero hc) hpair
  have hX:leftApply p X=0:=by
    rw [show X=T.U j-lam • T.U i from rfl,map_sub,map_smul,hU,sub_self]
  let H:Submodule K (Fin 3→K):=(dotLin p).ker
  have hH:Module.finrank K H=2:=by
    have he:=nonzeroForm_ker_finrank (dotLin p) (fun hz=>hp (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card] at he
    simp at he
    change Module.finrank K (dotLin p).ker=2
    omega
  let G:=insert j I₀
  have hG:G.card=9:=by rw [show G=insert j I₀ from rfl,Finset.card_insert_of_notMem hj,h8]
  have hmem:∀k∈G,S.U k∈columnBank H:=by
    intro k hk
    have hzero:leftApply p (S.U k)=0:=by
      rcases Finset.mem_insert.mp hk with rfl|hk
      · simpa [S,MatrixTape.exchange] using hX
      · have hkne:k≠j:=fun he=>hj (he ▸ hk)
        simpa [S,MatrixTape.exchange,hkne] using hplane k hk
    apply (wRow_eq_zero_iff S.rotate p k).mp
    change Matrix.vecMul p (S.U k)=0
    rw [←leftApply_eq_vecMul]
    exact hzero
  have hcap:=exact_plane_capacity8 hS hI
  have h9:=hcap H hH G hmem
  omega

#print axioms minimal_V_nonzero
#print axioms pair_exchange_plane9
end M3High222
