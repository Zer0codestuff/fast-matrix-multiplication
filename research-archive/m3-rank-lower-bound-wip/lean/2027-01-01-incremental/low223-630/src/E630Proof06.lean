import E630Proof06B
import E627FinalPack01


/- Exact body of PhysicalLifts630.lean; imports hoisted. -/
/-! Exact seven free-coordinate lifts on the unknown banks. SOURCE DRAFT. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

def liftU630 : (Fin 7→K)→ₗ[K] M3Low223.Mat3 (K:=K) where
  toFun v:=Matrix.of ![![v 0,-v 2,v 1],![-v 4,v 2,v 3],![v 4,v 5,v 6]]
  map_add' u v:=by
    ext i j;fin_cases i <;>fin_cases j <;>simp [Matrix.of_apply,Matrix.add_apply,Pi.add_apply] <;>ring
  map_smul' c v:=by
    ext i j;fin_cases i <;>fin_cases j <;>simp [Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] <;>ring

def liftV630 : (Fin 7→K)→ₗ[K] M3Low223.Mat3 (K:=K) where
  toFun v:=Matrix.of ![![v 0,0,v 1],![0,v 2,v 3],![v 4,v 5,v 6]]
  map_add' u v:=by
    ext i j;fin_cases i <;>fin_cases j <;>simp [Matrix.of_apply,Matrix.add_apply,Pi.add_apply]
  map_smul' c v:=by
    ext i j;fin_cases i <;>fin_cases j <;>simp [Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]

theorem proj_liftU630 (v:Fin 7→K):projSeven630 (liftU630 v)=v:=by
  funext j;fin_cases j <;>rfl

theorem proj_liftV630 (v:Fin 7→K):projSeven630 (liftV630 v)=v:=by
  funext j;fin_cases j <;>rfl

theorem liftU_injective630:Function.Injective (liftU630 (K:=K)):=by
  intro u v h
  have he:=congrArg projSeven630 h
  simpa only [proj_liftU630] using he

theorem liftV_injective630:Function.Injective (liftV630 (K:=K)):=by
  intro u v h
  have he:=congrArg projSeven630 h
  simpa only [proj_liftV630] using he

theorem unknown_U_lift630 {T:Tape730 (K:=K)} (C:ExactTable630 T)
    (i:Fin 21) (hi:i∈unknown627):liftU630 (projSeven630 (T.U i))=T.U i:=by
  have h0:T.alpha (Matrix.vecMulVec vec0 p0_630) i=0:=by
    by_contra hn
    have hm:i∈A0set630:=by
      rw [←C.stations.A0];simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.alpha,MatrixTape.beta,p0_630,p1_630] using hn
    exact (Finset.mem_sdiff.mp hi).2 ((show A0set630⊆assigned627 by decide) hm)
  have h1:T.alpha (Matrix.vecMulVec vec1 p1_630) i=0:=by
    by_contra hn
    have hm:i∈A1set630:=by
      rw [←C.stations.A1];simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.alpha,MatrixTape.beta,p0_630,p1_630] using hn
    exact (Finset.mem_sdiff.mp hi).2 ((show A1set630⊆assigned627 by decide) hm)
  have h10:T.U i 1 0= -T.U i 2 0:=by
    simp [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate,Matrix.trace,Matrix.mul_apply,
      Matrix.vecMulVec_apply,Fin.sum_univ_three,vec0,p0_630] at h0
    linear_combination h0
  have h01:T.U i 0 1= -T.U i 1 1:=by
    simp [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate,Matrix.trace,Matrix.mul_apply,
      Matrix.vecMulVec_apply,Fin.sum_univ_three,vec1,p1_630] at h1
    linear_combination h1
  ext a b;fin_cases a <;>fin_cases b <;>
    simp [liftU630,Matrix.of_apply,projSeven630,freeCoord630,h10,h01]

theorem unknown_V_lift630 {T:Tape730 (K:=K)} (C:ExactTable630 T)
    (i:Fin 21) (hi:i∈unknown627):liftV630 (projSeven630 (T.V i))=T.V i:=by
  have h0:T.beta (Matrix.vecMulVec vec0 vec1) i=0:=by
    by_contra hn
    have hm:i∈B0set630:=by
      rw [←C.stations.B0];simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.alpha,MatrixTape.beta,p0_630,p1_630] using hn
    exact (Finset.mem_sdiff.mp hi).2 ((show B0set630⊆assigned627 by decide) hm)
  have h1:T.beta (Matrix.vecMulVec vec1 vec0) i=0:=by
    by_contra hn
    have hm:i∈B1set630:=by
      rw [←C.stations.B1];simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.alpha,MatrixTape.beta,p0_630,p1_630] using hn
    exact (Finset.mem_sdiff.mp hi).2 ((show B1set630⊆assigned627 by decide) hm)
  have h10:T.V i 1 0=0:=by
    simpa [MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate,Matrix.trace,Matrix.mul_apply,
      Matrix.vecMulVec_apply,Fin.sum_univ_three,vec0,vec1] using h0
  have h01:T.V i 0 1=0:=by
    simpa [MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate,Matrix.trace,Matrix.mul_apply,
      Matrix.vecMulVec_apply,Fin.sum_univ_three,vec0,vec1] using h1
  ext a b;fin_cases a <;>fin_cases b <;>
    simp [liftV630,Matrix.of_apply,projSeven630,freeCoord630,h10,h01]

theorem literal_span_lift630 (L:(Fin 7→K)→ₗ[K]M3Low223.Mat3 (K:=K))
    (v:Fin 21→M3Low223.Mat3 (K:=K)) (G:Finset (Fin 21))
    (hrec:∀i∈G,L (projSeven630 (v i))=v i):
    (labelSpan (K:=K) (fun i=>projSeven630 (v i)) G).map L=labelSpan (K:=K) v G:=by
  change (Submodule.span K (Set.range fun i:{j // j∈G}=>projSeven630 (v i.val))).map L=
    Submodule.span K (Set.range fun i:{j // j∈G}=>v i.val)
  rw [Submodule.map_span]
  congr 1
  ext x;constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(hrec i i.property).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,hrec i i.property⟩

theorem proj_U_rank630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (G:Finset (Fin 21))
    (hG:G⊆unknown627):
    Module.finrank K (labelSpan (K:=K) (fun i=>projSeven630 (T.U i)) G)=
      Module.finrank K (labelSpan (K:=K) T.U G):=by
  have he:=(Submodule.equivMapOfInjective liftU630 liftU_injective630
    (labelSpan (K:=K) (fun i=>projSeven630 (T.U i)) G)).finrank_eq
  rw [literal_span_lift630 liftU630 T.U G (fun i hi=>unknown_U_lift630 C i (hG hi))] at he
  exact he

theorem proj_V_rank630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (G:Finset (Fin 21))
    (hG:G⊆unknown627):
    Module.finrank K (labelSpan (K:=K) (fun i=>projSeven630 (T.V i)) G)=
      Module.finrank K (labelSpan (K:=K) T.V G):=by
  have he:=(Submodule.equivMapOfInjective liftV630 liftV_injective630
    (labelSpan (K:=K) (fun i=>projSeven630 (T.V i)) G)).finrank_eq
  rw [literal_span_lift630 liftV630 T.V G (fun i hi=>unknown_V_lift630 C i (hG hi))] at he
  exact he

#print axioms unknown_U_lift630
#print axioms unknown_V_lift630
#print axioms proj_U_rank630
#print axioms proj_V_rank630
end M3Low630
