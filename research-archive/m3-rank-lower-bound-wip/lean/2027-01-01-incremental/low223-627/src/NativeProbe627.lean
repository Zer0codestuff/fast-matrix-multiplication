import ChartNormalize627
import Chart730Cancellation
/-! Sparse bilinear probe of the native tensor. The two other
physical modes are literal coefficient banks, not projected ranks. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

abbrev ProbeTerm627 (K:Type*):=K×Fin 3×Fin 3×Fin 3×Fin 3

def probe627 (L:List (ProbeTerm627 K)) (V W:M3Low223.Mat3 (K:=K)):K:=
  (L.map (fun x=>x.1*V x.2.1 x.2.2.1*W x.2.2.2.1 x.2.2.2.2)).sum

def probeNative627 (L:List (ProbeTerm627 K)) (A:M3Low223.Mat3 (K:=K)):K:=
  (L.map (fun x=>x.1*(if x.2.2.1=x.2.2.2.1 then A x.2.1 x.2.2.2.2 else 0))).sum

theorem native_probe627 {T:Tape730 (K:=K)} (h:T.BrentExact) (A:M3Low223.Mat3 (K:=K))
    (L:List (ProbeTerm627 K)):
    ∑i,T.alpha A i*probe627 L (T.V i) (T.W i)=probeNative627 L A:=by
  induction L with
  | nil=>simp [probe627,probeNative627]
  | cons x L ih=>
    rcases x with ⟨c,q,s,t,p⟩
    simp only [probe627,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]
    change (∑i,T.alpha A i*(c*T.V i q s*T.W i t p))+
      (∑i,T.alpha A i*probe627 L (T.V i) (T.W i))=_
    rw [ih]
    have he:(∑i,T.alpha A i*(c*T.V i q s*T.W i t p))=
      c*(∑i,T.alpha A i*T.V i q s*T.W i t p):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi;ring
    rw [he,h.alpha_slice]
    rfl

def multiple627:Finset (Fin 21):={0,1,2,3,4,5}

theorem native_probe_six627 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (A:M3Low223.Mat3 (K:=K)) (L:List (ProbeTerm627 K))
    (hzero:∀i∉multiple627,T.alpha A i*probe627 L (T.V i) (T.W i)=0):
    probeNative627 L A=
      T.alpha A 0*probe627 L (T.V 0) (T.W 0)+
      T.alpha A 1*probe627 L (T.V 1) (T.W 1)+
      T.alpha A 2*probe627 L (T.V 2) (T.W 2)+
      T.alpha A 3*probe627 L (T.V 3) (T.W 3)+
      T.alpha A 4*probe627 L (T.V 4) (T.W 4)+
      T.alpha A 5*probe627 L (T.V 5) (T.W 5):=by
  rw [←native_probe627 h A L,←Finset.sum_subset (Finset.subset_univ multiple627)
    (fun i _ hi=>hzero i hi)]
  simp [multiple627,Finset.sum_insert]
  ring

#print axioms native_probe627
#print axioms native_probe_six627
end M3Low627
