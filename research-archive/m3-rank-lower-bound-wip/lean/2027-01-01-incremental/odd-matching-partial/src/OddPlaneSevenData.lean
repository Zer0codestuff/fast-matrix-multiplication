import OddNormal
import CapacityIntegration
import PlaneSevenFamily
import CriticalFlag

/-! Exact old-axis plane7 gives a four-dimensional projected probe
code and five-dimensional native relation space. The stationary
versus growth-one alternative is derived, not assumed. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem odd_Bfamily_two666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (hB:∀j,oddSetsB j⊆I₀):2≤Module.finrank K (planeBFamily R.T (basisE 2) I₀):=by
  classical
  let B:Fin 2→M:=fun j=>Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j))
  have hBmem (j:Fin 2):B j∈planeBFamily R.T (basisE 2) I₀:=by
    apply (planeBFamily_membership R.T (basisE 2) I₀ (B j)).mpr
    refine ⟨?_,?_⟩
    · rw [leftApply_eq_vecMul]
      fin_cases j <;> simp [B,oldAxis,oppositeAxis,Matrix.vecMul_vecMulVec,basisE,dotProduct]
    · intro i hi
      have hh:i∉activeSlice R.T.rotate.rotate (B j):=by
        change i∉activeSlice R.T.rotate.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))
        rw [R.Beq]
        exact fun he=>hi (hB j he)
      simpa [activeSlice,MatrixTape.beta] using hh
  have hli:LinearIndependent K B:=by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have hh:=congrFun (congrFun hc (oldAxis j)) (oppositeAxis j)
    fin_cases j <;> simpa [B,Fin.sum_univ_two,oldAxis,oppositeAxis,basisE,Matrix.vecMulVec_apply] using hh
  have hsub:Submodule.span K (Set.range B)≤planeBFamily R.T (basisE 2) I₀:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hBmem j
  have hdim:=Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hli,Fintype.card_fin] at hdim
  exact hdim

theorem odd_plane7_beta_rank666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (h7:I₀.card=7) (hB:∀j,oddSetsB j⊆I₀):
    Module.finrank K (exteriorBeta R.T (basisE 2) (Finset.univ\I₀)).range=4:=by
  classical
  let r:V:=basisE 2
  have hr:r≠0:=by
    intro hz
    have he:=congrFun hz (2:Fin 3)
    simpa [r,basisE] using he
  let J:=Finset.univ\I₀
  let Z:=(leftApply (Q:=Fin 3) r).ker
  let f:=exteriorBeta R.T r J
  have hz:=leftApply_ker_finrank (Q:=Fin 3) r hr
  change Module.finrank K Z+3=3*3 at hz
  have hf:=LinearMap.finrank_range_add_finrank_ker f
  change Module.finrank K f.range+Module.finrank K f.ker=Module.finrank K Z at hf
  have hEq:Module.finrank K f.ker=Module.finrank K (planeBFamily R.T r I₀):=
    (Submodule.equivMapOfInjective Z.subtype Subtype.val_injective f.ker).finrank_eq
  have h2:=odd_Bfamily_two666 R I₀ hB
  change 2≤Module.finrank K (planeBFamily R.T r I₀) at h2
  have hJ:(Finset.univ\J).card≤8:=by
    have hh:Finset.univ\J=I₀:=by ext i;simp [J]
    rw [hh,h7]
    decide
  have hlo:=exterior_beta_rank_lower R.exact (by simp) (by simp) (by simp) r hr J hJ
  change 4≤Module.finrank K f.range at hlo
  change Module.finrank K f.range=4
  omega

structure OddPlaneSevenData (T:Tape) (r:V) (J:Finset (Fin 21)) where
  Z : Finset (Fin 21)
  Zsub : Z⊆J
  Zcard : Z.card≤3
  Zexact : ∀i,i∈Z↔i∈J∧T.V i∈rowOnlyBank (K∙r)
  x : V
  y : V
  u : {i // i∈J}→K
  v : {i // i∈J}→K
  uEq : ∀i,u i=T.gamma (Matrix.vecMulVec x r) i
  vEq : ∀i,v i=T.gamma (Matrix.vecMulVec y r) i
  uNZ : ∀i,u i≠0
  vNZ : ∀i,v i≠0
  sep : ∀i j,v i/u i=v j/u j→wRow T r i∈K∙wRow T r j
  Sdim : Module.finrank K (probeCode T r J x)=4
  Rdim : Module.finrank K (exteriorRelations T J)=5
  S_le_R : probeCode T r J x≤exteriorRelations T J
  multiplier : ∀a:V,(probeCode T r J x).map (M3CriticalFive.diagMul (fun i : {i // i∈J}=>T.gamma (Matrix.vecMulVec a r) i/u i))
    ≤exteriorRelations T J

set_option maxHeartbeats 800000 in
theorem odd_plane7_data666 (R:NormalOdd666 K) (I₀:Finset (Fin 21))
    (h7:I₀.card=7) (hB:∀j,oddSetsB j⊆I₀)
    (hplane:∀i∈I₀,wRow R.T (basisE 2) i=0)
    (hn:∀i∈Finset.univ\I₀,wRow R.T (basisE 2) i≠0):
    Nonempty (OddPlaneSevenData R.T (basisE 2) (Finset.univ\I₀)):=by
  classical
  let T:=R.T
  let r:V:=basisE 2
  have hr:r≠0:=by
    intro hz
    have he:=congrFun hz (2:Fin 3)
    simpa [r,basisE] using he
  let J:=Finset.univ\I₀
  let Z:=J.filter (fun i=>T.V i∈rowOnlyBank (K∙r))
  have hZ:Z⊆J:=Finset.filter_subset _ _
  have hzc:Z.card≤3:=exact_point_capacity3 R.exact.reverse.rotate (by simp) r hr Z
    (fun j hj=>(Finset.mem_filter.mp hj).2)
  have hzero:∀i∉J,wRow T r i=0:=fun i hi=>hplane i (by simpa [J] using hi)
  obtain ⟨x,y,hx,hy,hsep⟩:=exists_separated_probe_rows T r J hn
  let u:{i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec x r) j
  let v:{i // i∈J}→K:=fun j=>T.gamma (Matrix.vecMulVec y r) j
  have h4:=odd_plane7_beta_rank666 R I₀ h7 hB
  have hSd:Module.finrank K (probeCode T r J x)=4:=by
    rw [probeCode_finrank T r J x (fun i hi=>hx ⟨i,hi⟩)]
    exact h4
  have hJc:J.card=14:=by simp [J,Finset.card_sdiff,h7]
  have hR:=exteriorRelations_finrank R.exact r hr J hzero
  rw [hJc] at hR
  change Module.finrank K (exteriorRelations T J)+3*3=14 at hR
  have hRd:Module.finrank K (exteriorRelations T J)=5:=by omega
  have hS:=probeCode_le_relations R.exact r J hzero x
  have hmult (a:V):(probeCode T r J x).map (M3CriticalFive.diagMul (fun i : {i // i∈J}=>T.gamma (Matrix.vecMulVec a r) i/u i))
      ≤exteriorRelations T J:=by
    rintro z ⟨w,⟨b,hb,rfl⟩,rfl⟩
    have he:M3CriticalFive.diagMul (fun i : {i // i∈J}=>T.gamma (Matrix.vecMulVec a r) i/u i) (weightMap u b)
        =weightMap (fun i : {i // i∈J}=>T.gamma (Matrix.vecMulVec a r) i) b:=by
      funext i
      change T.gamma (Matrix.vecMulVec a r) i/u i*(u i*b i)=T.gamma (Matrix.vecMulVec a r) i*b i
      have hu0:u i≠0:=hx i
      rw [←mul_assoc,div_mul_cancel₀ _ hu0]
    rw [he]
    exact probeCode_le_relations R.exact r J hzero a ⟨b,hb,rfl⟩
  exact ⟨⟨Z,hZ,hzc,fun i=>Finset.mem_filter,x,y,u,v,fun i=>rfl,fun i=>rfl,hx,hy,hsep,hSd,hRd,hS,hmult⟩⟩

namespace OddPlaneSevenData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:Fin 3→K} {J:Finset (Fin 21)} (D:OddPlaneSevenData T r J)
theorem stationary_or_growth_flag666 :
    (∀z∈probeCode T r J D.x,(fun i=>D.v i/D.u i)*z∈probeCode T r J D.x) ∨
    Nonempty (GrowthFlag (probeCode T r J D.x) (exteriorRelations T J) (fun i=>D.v i/D.u i)):=by
  classical
  let S:=probeCode T r J D.x
  let R:=exteriorRelations T J
  let t:({i // i∈J}→K):=fun i=>D.v i/D.u i
  have hmap:S.map (M3CriticalFive.diagMul t)≤R:=by
    have h:=D.multiplier D.y
    change S.map (M3CriticalFive.diagMul (fun i : {i // i∈J}=>T.gamma (Matrix.vecMulVec D.y r) i/D.u i))≤R at h
    have he:t=(fun i : {i // i∈J}=>T.gamma (Matrix.vecMulVec D.y r) i/D.u i):=by funext i; exact congrArg (fun z=>z/D.u i) (D.vEq i)
    rw [he]
    exact h
  by_cases h:S.map (M3CriticalFive.diagMul t)≤S
  · exact Or.inl (fun z hz=>h ⟨z,hz,rfl⟩)
  · have hlt:S<S⊔S.map (M3CriticalFive.diagMul t):=lt_of_le_of_ne le_sup_left (fun he=>h (calc S.map (M3CriticalFive.diagMul t)≤S⊔S.map (M3CriticalFive.diagMul t):=le_sup_right
      _=S:=he.symm))
    have hdim:=Submodule.finrank_lt_finrank_of_lt hlt
    have hsub:S⊔S.map (M3CriticalFive.diagMul t)≤R:=sup_le D.S_le_R hmap
    have he:R=S⊔S.map (M3CriticalFive.diagMul t):=(Submodule.eq_of_le_of_finrank_le hsub (by
      change Module.finrank K (exteriorRelations T J)≤Module.finrank K ↥((S⊔S.map (M3CriticalFive.diagMul t)):Submodule K ({i // i∈J}→K))
      rw [D.Rdim]
      change Module.finrank K (probeCode T r J D.x)<_ at hdim
      rw [D.Sdim] at hdim
      omega)).symm
    exact Or.inr (growth_flag_exists S R t he (by change Module.finrank K (exteriorRelations T J)=Module.finrank K (probeCode T r J D.x)+1;rw [D.Sdim,D.Rdim]))

end OddPlaneSevenData
#print axioms odd_Bfamily_two666
#print axioms odd_plane7_beta_rank666
#print axioms odd_plane7_data666
#print axioms OddPlaneSevenData.stationary_or_growth_flag666
end M3Odd222
