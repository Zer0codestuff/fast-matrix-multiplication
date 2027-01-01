import NativeProbe627
import RestrictedTape
import ConductorOverlap
/-! Normalize an extra physical test against two old atoms by removing
their independent coordinate evaluations. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem twoPivotIndependent627 (X Y:M3Low223.Mat3 (K:=K))
    (p q r s:Fin 3) (hx:X p q=1) (hxy:X r s=0)
    (hyx:Y p q=0) (hy:Y r s=1):
    LinearIndependent K (![X,Y]:Fin 2→M3Low223.Mat3 (K:=K)):=by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  change c 0•X+c 1•Y=0 at hc
  fin_cases i
  · have hh:=congrFun (congrFun hc p) q
    simpa [hx,hyx,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using hh
  · have hh:=congrFun (congrFun hc r) s
    simpa [hxy,hy,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using hh

theorem twoPivotOutside627 (X Y Z:M3Low223.Mat3 (K:=K))
    (p q r s:Fin 3) (hx:X p q=1) (hxy:X r s=0)
    (hyx:Y p q=0) (hy:Y r s=1)
    (hz:Z≠0) (hz0:Z p q=0) (hz1:Z r s=0):
    Z∉Submodule.span K ({X,Y}:Set (M3Low223.Mat3 (K:=K))):=by
  intro hm
  obtain ⟨x,y,h⟩:=Submodule.mem_span_pair.mp hm
  have he0:=congrFun (congrFun h p) q
  have he1:=congrFun (congrFun h r) s
  have h0:x=0:=by simpa [hx,hyx,hz0,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using he0
  have h1:y=0:=by simpa [hxy,hy,hz1,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using he1
  apply hz
  simpa [h0,h1] using h.symm

theorem twoPivotNormalized627 (E:Submodule K (M3Low223.Mat3 (K:=K))) (X Y:M3Low223.Mat3 (K:=K))
    (p q r s:Fin 3) (hx:X p q=1) (hxy:X r s=0)
    (hyx:Y p q=0) (hy:Y r s=1) (hX:X∈E) (hY:Y∈E)
    (hE:2<Module.finrank K E):
    ∃A∈E,A≠0∧ A p q=0∧A r s=0:=by
  classical
  let L:=Submodule.span K ({X,Y}:Set (M3Low223.Mat3 (K:=K)))
  have hL:Module.finrank K L=2:=by
    change Module.finrank K (Submodule.span K ({X,Y}:Set (M3Low223.Mat3 (K:=K))))=2
    rw [←pair_range730 X Y,finrank_span_eq_card (twoPivotIndependent627 X Y p q r s hx hxy hyx hy),Fintype.card_fin]
  have hnot:¬E≤ L:=by
    intro he
    have hh:=Submodule.finrank_mono he
    omega
  have hnot':∃A:M3Low223.Mat3 (K:=K),A∈E∧A∉L:=by
    by_contra! h
    exact hnot h
  obtain ⟨A,hA,ho⟩:=hnot'
  let B:=A-(A p q)•X-(A r s)•Y
  have hB:B∈E:=E.sub_mem (E.sub_mem hA (E.smul_mem _ hX)) (E.smul_mem _ hY)
  have he0:B p q=0:=by simp [B,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hx,hyx]
  have he1:B r s=0:=by simp [B,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hxy,hy]
  have hBn:B≠0:=by
    intro hz;apply ho
    have hX':X∈L:=Submodule.subset_span (by simp)
    have hY':Y∈L:=Submodule.subset_span (by simp)
    have h:=L.add_mem (L.smul_mem (A p q) hX') (L.smul_mem (A r s) hY')
    convert h using 1
    have hh:B+(A r s)•Y+(A p q)•X=A:=by dsimp [B];abel
    rw [hz,zero_add] at hh
    exact hh.symm.trans (add_comm _ _)
  exact ⟨B,hB,hBn,he0,he1⟩

theorem threeTestsContrad627 [IsAlgClosed K] {T:Tape730 (K:=K)} (h:T.BrentExact)
    (X Y Z:M3Low223.Mat3 (K:=K)) (p q r s:Fin 3)
    (hx:X p q=1) (hxy:X r s=0) (hyx:Y p q=0) (hy:Y r s=1)
    (hz:Z≠0) (hz0:Z p q=0) (hz1:Z r s=0)
    (G:Finset (Fin 21)) (hc:G.card≤8)
    (hX:X∈testSpace T G) (hY:Y∈testSpace T G) (hZ:Z∈testSpace T G):False:=by
  have hi:=extend_two_axes730 X Y Z (twoPivotIndependent627 X Y p q r s hx hxy hyx hy)
    (twoPivotOutside627 X Y Z p q r s hx hxy hyx hy hz hz0 hz1)
  have hs:Submodule.span K (Set.range (![X,Y,Z]:Fin 3→M3Low223.Mat3 (K:=K)))≤ testSpace T G:=by
    apply Submodule.span_le.mpr
    rintro a ⟨i,rfl⟩
    fin_cases i
    · exact hX
    · exact hY
    · exact hZ
  have h3:=Submodule.finrank_mono hs
  rw [finrank_span_eq_card hi,Fintype.card_fin] at h3
  have h2:=testSpace_finrank_le_two h (by simp) (by simp) (by simp) G hc
  exact (by omega : ¬3≤2) (h3.trans h2)

#print axioms twoPivotIndependent627
#print axioms twoPivotOutside627
#print axioms twoPivotNormalized627
#print axioms threeTestsContrad627
end M3Low627
