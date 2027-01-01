import BR09ThinCheck0Pack
import BR09ThinCheck1Pack


/- SOURCE R09ThinAssigned.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent M3R09Linear
open scoped BigOperators
variable {K:Type*} [Field K] [M3R09Linear.LinearCertificate]
theorem thinChecks_all (mixed:Bool) (t:Fin 3):thinChecks mixed t=true:=by
  cases mixed <;>fin_cases t
  · exact thinCheck0
  · exact thinCheck1
  · exact thinCheck2
  · exact thinCheck3
  · exact thinCheck4
  · exact thinCheck5
theorem thinAssigned_size (mixed:Bool) (t:Fin 3) (h: mixed=false∨t≠1):
    (thinAssigned mixed t).toFinset.card=10:=by
  cases mixed <;>fin_cases t <;>simp [thinAssigned] at h ⊢ <;>decide

theorem probeExpr_eval (x:Fin 3→K) (hx:∀i,x i≠0) (D:LiteralChart x)
    (s:Fin 12) (t:Fin 3) (j a b:Fin 9):
    let y:Fin 3→K:=![actualZ D 47,actualZ D 192,actualZ D 202]
    eval x y (probeExpr s t j a b)=
      D.bank t (assignedLabel s) j.val*D.bank (nextMode t) (assignedLabel s) a.val*
        D.bank (prevMode t) (assignedLabel s) b.val:=by
  fin_cases t
  · exact assignedCellExpr_eval x hx D s j a b
  · change eval x ![actualZ D 47,actualZ D 192,actualZ D 202] (assignedCellExpr s b j a)=
      D.bank 1 (assignedLabel s) j.val*D.bank 2 (assignedLabel s) a.val*D.bank 0 (assignedLabel s) b.val
    rw [assignedCellExpr_eval x hx D s b j a]
    ring
  · change eval x ![actualZ D 47,actualZ D 192,actualZ D 202] (assignedCellExpr s a b j)=
      D.bank 2 (assignedLabel s) j.val*D.bank 0 (assignedLabel s) a.val*D.bank 1 (assignedLabel s) b.val
    rw [assignedCellExpr_eval x hx D s a b j]
    ring

theorem old_label_Rzero (x:Fin 3→K) (hx:∀i,x i≠0) (mixed:Bool)
    (D:LiteralChart (terminalBase mixed x))
    (hY:(![actualZ D 47,actualZ D 192,actualZ D 202]:Fin 3→K)=terminalShear mixed x)
    (t:Fin 3) (s:Fin 12) (hs:s∈thinAssigned mixed t):
    D.bank t (assignedLabel s) 3=0∧D.bank t (assignedLabel s) 6=0:=by
  classical
  have hx':∀i,terminalBase mixed x i≠0:=by
    intro i;cases mixed <;>fin_cases i <;>simp [terminalBase,hx]
  obtain ⟨a,ha,ha0⟩:=exists_nonzero_free _ hx' D (nextMode t) (assignedLabel s)
  obtain ⟨b,hb,hb0⟩:=exists_nonzero_free _ hx' D (prevMode t) (assignedLabel s)
  have he:slotOfLabel (assignedLabel s)=s.val:=by
    change min s.val 12=s.val
    omega
  rw [he] at ha hb
  have hc:=List.all_eq_true.mp (thinChecks_all mixed t) s hs
  have hzero (j:Fin 9) (hj:j∈([3,6]:List (Fin 9))):D.bank t (assignedLabel s) j.val=0:=by
    have hh:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc j hj) a.val ha) b.val hb
    have hz:=M3Laurent.eqCheck_correct x hh
    change M3Laurent.eval x (specializeTerminal mixed (probeExpr s t j
      ⟨a.val%9,Nat.mod_lt _ (by decide)⟩ ⟨b.val%9,Nat.mod_lt _ (by decide)⟩))=0 at hz
    rw [show (⟨a.val%9,Nat.mod_lt _ (by decide)⟩:Fin 9)=a from Fin.ext (Nat.mod_eq_of_lt a.isLt),
        show (⟨b.val%9,Nat.mod_lt _ (by decide)⟩:Fin 9)=b from Fin.ext (Nat.mod_eq_of_lt b.isLt),
        specializeTerminal_eval mixed x hx,←hY,probeExpr_eval _ hx' D] at hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hb0)).resolve_right ha0
  exact ⟨hzero 3 (by decide),hzero 6 (by decide)⟩

noncomputable def residualRzeroCount {x:Fin 3→K} (D:LiteralChart x) (t:Fin 3):Nat:=by
  classical
  exact ∑i:Fin 9,if D.bank t (unknownLabel i) 3=0∧D.bank t (unknownLabel i) 6=0 then 1 else 0

/-- All terminal witnesses retain the needed physical thin-seven capacity:
at most three of the nine residual labels can vanish on the R pencil. -/
theorem terminal_residual_Rzero_le3 (x:Fin 3→K) (hx:∀i,x i≠0) (mixed:Bool)
    (D:LiteralChart (terminalBase mixed x))
    (hY:(![actualZ D 47,actualZ D 192,actualZ D 202]:Fin 3→K)=terminalShear mixed x)
    (t:Fin 3) (ht:mixed=false∨t≠1):residualRzeroCount D t≤3:=by
  classical
  let f:Fin 12→Nat:=fun s=>if D.bank t (assignedLabel s) 3=0∧D.bank t (assignedLabel s) 6=0 then 1 else 0
  have hknown:10≤∑s:Fin 12,f s:=by
    let L:Finset (Fin 12):=(thinAssigned mixed t).toFinset
    have hL:L.card=10:=thinAssigned_size mixed t ht
    have he:∑s∈L,f s=10:=by
      calc
        _=∑s∈L,1:=by
          apply Finset.sum_congr rfl
          intro s hs
          have hh:=old_label_Rzero x hx mixed D hY t s (List.mem_toFinset.mp hs)
          simp [f,hh.1,hh.2]
        _=10:=by simp [hL]
    rw [←he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
  have hT:=D.thin t (3:Fin 9) 6 (by decide) (Or.inr rfl)
  unfold zeroCount at hT
  rw [Fin.sum_univ_add (a:=12) (b:=9)] at hT
  change (∑s:Fin 12,f s)+residualRzeroCount D t≤13 at hT
  omega

end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.terminal_residual_Rzero_le3
