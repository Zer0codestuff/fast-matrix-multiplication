import RegularBinaryPencilRoots
import RegularStationInnerProjections
/-! Project each native response onto the two nonspecial output
coordinates and restrict its physical input to the same two units.
The three reciprocal station inner directions force its binary
pencil determinant to vanish identically. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

noncomputable def binaryResponseAt
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (axes:Fin 2→Fin 3) : (Fin 3→K)→ₗ[K]Matrix (Fin 2) (Fin 2) K where
  toFun theta:=Matrix.of fun p q=>((PartialRep T eta G hB (unitVec (axes q)) w).val.mulVec theta) (axes p)
  map_add' x y:=by ext p q;simp [Matrix.mulVec_add]
  map_smul' t x:=by ext p q;simp [Matrix.mulVec_smul]

theorem binaryResponseAt_eta
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G) (axes:Fin 2→Fin 3) :
    binaryResponseAt T eta G hB w axes eta=0 := by
  ext p q
  change ((PartialRep T eta G hB (unitVec (axes q)) w).val.mulVec eta) (axes p)=0
  rw [partialRep_input_zero]
  rfl

theorem binary_response_plane_det_zero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (axes:Fin 2→Fin 3) (k l theta:Fin 3→K) (hk:∀ p,k (axes p)=0)
    (hplane:∀ q,((PartialRep T eta G hB (unitVec (axes q)) w).val.mulVec theta)∈(K∙k)⊔(K∙l)) :
    (binaryResponseAt T eta G hB w axes theta).det=0:=by
  have hform(q:Fin 2):∃ t:K,∀ p:Fin 2,((binaryResponseAt T eta G hB w axes theta) p q)=t*l (axes p):=by
    obtain ⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp (hplane q)
    obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp hx
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hy
    refine ⟨t,fun p=>?_⟩
    have hh:=congrFun he (axes p)
    rw [←hs,←ht,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hk,mul_zero,zero_add] at hh
    exact hh.symm
  obtain ⟨s,hs⟩:=hform 0
  obtain ⟨t,ht⟩:=hform 1
  rw [Matrix.det_fin_two,hs,hs,ht,ht]
  ring

def binaryProbeLift (theta0 theta1:Fin 3→K) : (Fin 2→K)→ₗ[K](Fin 3→K) where
  toFun v:=v 0•theta0+v 1•theta1
  map_add' x y:=by simp [Pi.add_apply,add_smul];abel
  map_smul' t x:=by simp [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul]

theorem RegularResponseRows.binary_response_project
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (w:partialSecondConductor T eta G) (axes:Fin 2→Fin 3) (theta:Fin 3→K) :
    binaryResponseAt T eta G hB w axes theta=
      ((binaryResponseAt T eta G hB w axes).comp (binaryProbeLift c.theta0 c.theta1)) (c.project theta):=by
  obtain ⟨r,hr⟩:=c.physical_probe_decompose heta theta
  let F:=binaryResponseAt T eta G hB w axes
  have hF:F theta=dotProduct c.f theta•F c.theta0+dotProduct c.g theta•F c.theta1:=by
    conv_lhs=>rw [hr,map_add,map_add,map_smul,map_smul,map_smul,binaryResponseAt_eta,smul_zero,zero_add]
  change F theta=F ((c.project theta 0)•c.theta0+(c.project theta 1)•c.theta1)
  rw [hF,map_add,map_smul,map_smul]
  rfl

theorem RegularResponseRows.binary_response_station_roots
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (w:partialSecondConductor T eta G) (axes:Fin 2→Fin 3) (k a s:Fin 3→K)
    (hk:∀ p,k (axes p)=0) (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (d:(activeSlice T (Matrix.vecMulVec a s))→Fin 3→K)
    (hdir:∀ i,c.project (d i)≠0) (hpair:∀ i j,i≠j→c.project (d i)∉K∙c.project (d j))
    (hplane:∀ (i:(activeSlice T (Matrix.vecMulVec a s))) q,
      ((PartialRep T eta G hB (unitVec (axes q)) w).val.mulVec (d i))∈(K∙k)⊔(K∙(T.W i.val).mulVec a)) :
    ∀ theta,(binaryResponseAt T eta G hB w axes theta).det=0:=by
  classical
  let J:Type _ := (activeSlice T (Matrix.vecMulVec a s))
  have hJ:Fintype.card J=Fintype.card (Fin 3):=by rw [Fintype.card_coe,h3,Fintype.card_fin]
  let e:J≃Fin 3:=Fintype.equivOfCardEq hJ
  let F:=(binaryResponseAt T eta G hB w axes).comp (binaryProbeLift c.theta0 c.theta1)
  have hz(i:J):(F (c.project (d i))).det=0:=by
    rw [←c.binary_response_project heta G hB w axes (d i)]
    exact binary_response_plane_det_zero T eta G hB w axes k _ (d i) hk (hplane i)
  have hxy(i j:Fin 3)(hij:i≠j):c.project (d (e.symm i))∉K∙c.project (d (e.symm j)):=
    hpair _ _ (fun he=>hij (e.symm.injective he))
  have hAll:=binary_pencil_three_roots F _ _ _ (hdir (e.symm 0))
    (hxy 1 0 (by decide)) (hxy 2 0 (by decide)) (hxy 2 1 (by decide))
    (hz (e.symm 0)) (hz (e.symm 1)) (hz (e.symm 2))
  intro theta
  rw [c.binary_response_project heta G hB w axes theta]
  exact hAll _

#print axioms RegularResponseRows.binary_response_station_roots
end M3Atoms
