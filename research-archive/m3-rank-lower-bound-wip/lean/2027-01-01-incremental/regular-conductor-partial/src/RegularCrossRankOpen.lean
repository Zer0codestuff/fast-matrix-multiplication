import RegularCrossPlaneFamily
/-! Simultaneous generic rank-specialization for literal cross dyads
from fixed station and common-kernel axes, with arbitrary quad-tuples
of labels. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I J : Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I] [Fintype J]

def FixedCrossRankGeneric (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a k:Fin 3→K) : Prop :=
  ∀ (f:Fin 4→I) (x:Fin 3→K),
    Function.Injective (fourColumnMap (fun i=>crossDyadMap ((T.W (f i)).mulVec a) ((T.V (f i)).mulVec k)) x)→
    Function.Injective (fourColumnMap (fun i=>crossDyadMap ((T.W (f i)).mulVec a) ((T.V (f i)).mulVec k)) eta)

theorem fixedCrossRank_open_family (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (a k:J→Fin 3→K) :
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→∀ j,FixedCrossRankGeneric T eta (a j) (k j) := by
  classical
  let F:(J×(Fin 4→I))→Fin 4→(Fin 3→K)→ₗ[K]Matrix (Fin 3) (Fin 3) K:=fun j i=>
    crossDyadMap ((T.W (j.2 i)).mulVec (a j.1)) ((T.V (j.2 i)).mulVec (k j.1))
  obtain ⟨p,hp,hgen⟩:=finite_fourColumn_rank_open F
  exact ⟨p,hp,fun eta he j f x hx=>hgen eta he (j,f) x hx⟩

variable {V Y:Type*} [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]

theorem fourColumnMap_transport_inj_iff
    (F:Fin 4→(Fin 3→K)→ₗ[K]V) (F':Fin 4→(Fin 3→K)→ₗ[K]Y)
    (L:V→ₗ[K]Y) (hL:Function.Injective L) (s:Fin 4→K) (hs:∀ i,s i≠0)
    (hF:∀ i x,F' i x=s i•L (F i x)) (eta:Fin 3→K) :
    Function.Injective (fourColumnMap F' eta)↔Function.Injective (fourColumnMap F eta) := by
  have he (x:Fin 4→K):fourColumnMap F' eta x=L (fourColumnMap F eta (s*x)):=by
    change (∑ i,x i•F' i eta)=L (∑ i,(s i*x i)•F i eta)
    simp [hF,map_sum,map_smul,smul_smul,mul_comm]
  constructor
  · intro hinj u v huv
    let u':Fin 4→K:=fun i=>u i/s i
    let v':Fin 4→K:=fun i=>v i/s i
    have hu:s*u'=u:=by funext i;change s i*(u i/s i)=u i;field_simp [hs i]
    have hv:s*v'=v:=by funext i;change s i*(v i/s i)=v i;field_simp [hs i]
    have hh:u'=v':=hinj (by rw [he,he,hu,hv,huv])
    rw [←hu,←hv,hh]
  · intro hinj u v huv
    rw [he,he] at huv
    have hh:=hinj (hL huv)
    funext i
    exact mul_left_cancel₀ (hs i) (congrFun hh i)

theorem fixedCrossRankGeneric_transport
    (T T':MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a a' k k':Fin 3→K)
    (L:Matrix (Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 3) (Fin 3) K) (hL:Function.Injective L)
    (s:I→K) (hs:∀ i,s i≠0)
    (hF:∀ i x,crossDyadMap ((T'.W i).mulVec a') ((T'.V i).mulVec k') x=
      s i•L (crossDyadMap ((T.W i).mulVec a) ((T.V i).mulVec k) x))
    (h:FixedCrossRankGeneric T eta a k):FixedCrossRankGeneric T' eta a' k':=by
  intro f x hx
  let F:=fun i:Fin 4=>crossDyadMap ((T.W (f i)).mulVec a) ((T.V (f i)).mulVec k)
  let F':=fun i:Fin 4=>crossDyadMap ((T'.W (f i)).mulVec a') ((T'.V (f i)).mulVec k')
  have he (y:Fin 3→K):Function.Injective (fourColumnMap F' y)↔Function.Injective (fourColumnMap F y):=
    fourColumnMap_transport_inj_iff F F' L hL (fun i=>s (f i)) (fun i=>hs (f i)) (fun i y=>hF (f i) y) y
  exact (he eta).mpr (h f x ((he x).mp hx))

theorem fixedCrossRank_scale_axes (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a k:Fin 3→K)
    (s t:K) (hs:s≠0) (ht:t≠0) (h:FixedCrossRankGeneric T eta a k) :
    FixedCrossRankGeneric T eta (s•a) (t•k):=by
  apply fixedCrossRankGeneric_transport T T eta a (s•a) k (t•k) LinearMap.id Function.injective_id
    (fun _=>s*t) (fun _=>mul_ne_zero hs ht) _ h
  intro i x
  change Matrix.vecMulVec ((T.W i).mulVec (s•a)) (x ⨯₃ (T.V i).mulVec (t•k))=
    (s*t)•Matrix.vecMulVec ((T.W i).mulVec a) (x ⨯₃ (T.V i).mulVec k)
  rw [Matrix.mulVec_smul,Matrix.mulVec_smul,map_smul]
  ext p q
  simp [Matrix.vecMulVec_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem rescaleU_fixedCrossRankGeneric (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a k:Fin 3→K)
    (s:I→K) (hs:∀ i,s i≠0) (h:FixedCrossRankGeneric T eta a k) :
    FixedCrossRankGeneric (T.rescaleU s) eta a k:=by
  apply fixedCrossRankGeneric_transport T (T.rescaleU s) eta a a k k LinearMap.id Function.injective_id s hs _ h
  intro i x
  change Matrix.vecMulVec ((s i•T.W i).mulVec a) (x ⨯₃ (T.V i).mulVec k)=
    s i•Matrix.vecMulVec ((T.W i).mulVec a) (x ⨯₃ (T.V i).mulVec k)
  rw [Matrix.smul_mulVec]
  ext p q
  simp [Matrix.vecMulVec_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

theorem gaugePS_fixedCrossRankGeneric (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a k:Fin 3→K)
    (L Li R Ri:Matrix (Fin 3) (Fin 3) K) (hLi:Li*L=1) (hR:R*Ri=1) (h:FixedCrossRankGeneric T eta a k) :
    FixedCrossRankGeneric (T.gaugePS L Li R Ri) eta (L.mulVec a) (Ri.mulVec k):=by
  let F:Matrix (Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 3) (Fin 3) K:=mulLeftLin Ri
  have hi:Function.Injective F:=by
    intro X Y he
    have hh:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>R*M) he
    change R*(Ri*X)=R*(Ri*Y) at hh
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hR,Matrix.one_mul,Matrix.one_mul] at hh
    exact hh
  apply fixedCrossRankGeneric_transport T (T.gaugePS L Li R Ri) eta a (L.mulVec a) k (Ri.mulVec k) F hi
    (fun _=>1) (fun _=>one_ne_zero) _ h
  intro i x
  have h0:((T.gaugePS L Li R Ri).W i).mulVec (L.mulVec a)=Ri.mulVec ((T.W i).mulVec a):=by
    change (Ri*T.W i*Li).mulVec (L.mulVec a)=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_assoc,hLi,Matrix.mul_one]
    exact (Matrix.mulVec_mulVec _ _ _).symm
  have h1:((T.gaugePS L Li R Ri).V i).mulVec (Ri.mulVec k)=(T.V i).mulVec k:=by
    change (T.V i*R).mulVec (Ri.mulVec k)=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hR,Matrix.mul_one]
  change Matrix.vecMulVec _ (x ⨯₃ _)=(1:K)•(Ri*Matrix.vecMulVec _ (x ⨯₃ _))
  rw [h0,h1,one_smul,Matrix.mul_vecMulVec]

#print axioms fixedCrossRank_open_family
#print axioms fixedCrossRank_scale_axes
#print axioms gaugePS_fixedCrossRankGeneric
end M3Atoms
