import DummyAxisChoice730
/-! The third S-axis is the held column at the A0-only label 5.
The two other labels of that station supply the old B columns. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233 M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

structure SDummy730 (R:Raw730 K) where
  t : Fin 3→K
  ht : t≠0
  W5 : R.T.W 5=Matrix.vecMulVec t (R.A.row 0)
  hLI : LinearIndependent K (![R.B.col 0,R.B.col 1,t]:Fin 3→Fin 3→K)
  h0 : dotProduct (R.C.row 0) t≠0
  h1 : dotProduct (R.C.row 1) t=0
  h2 : dotProduct (R.C.row 2) t=0

theorem outer_left_line730 (a b c d:Fin 3→K) (ha:a≠0) (hb:b≠0)
    (hc:c≠0) (hd:d≠0) (he:Matrix.vecMulVec a b=Matrix.vecMulVec c d):
    K∙a=K∙c:=by
  exact (outer_scaled_lines730 a c b d ha hc hb hd 1 one_ne_zero (by simpa using he)).1

theorem outer_right_line730 (a b c d:Fin 3→K) (ha:a≠0) (hb:b≠0)
    (hc:c≠0) (hd:d≠0) (he:Matrix.vecMulVec a b=Matrix.vecMulVec c d):
    K∙b=K∙d:=by
  exact (outer_scaled_lines730 a c b d ha hc hb hd 1 one_ne_zero (by simpa using he)).2

theorem pair_span_lines730 (a b c d:Fin 3→K) (h1:K∙a=K∙c) (h2:K∙b=K∙d):
    Submodule.span K ({a,b}:Set (Fin 3→K))=Submodule.span K ({c,d}:Set (Fin 3→K)):=by
  rw [Submodule.span_insert,Submodule.span_insert,h1,h2]

theorem SDummy730_exists (R:Raw730 K):Nonempty (SDummy730 R):=by
  classical
  let idx:Fin 3→Fin 21:=![0,1,5]
  have h3:(activeSlice R.T.rotate (Matrix.vecMulVec (R.A.col 0) (R.A.row 0))).card=3:=by
    rw [R.A.support 0];decide
  obtain ⟨D⟩:=heldTriple730_exists R.exact.rotate (R.A.col 0) (R.A.row 0)
    (R.A.colNZ 0) (R.A.rowNZ 0) idx (by decide) h3
    (by intro j;rw [R.A.support 0];fin_cases j <;> decide)
  have hl (j:Fin 2):K∙D.d (Fin.castAdd 1 j)=K∙R.B.col j:=by
    have hB3:(activeSlice R.T.rotate.rotate (Matrix.vecMulVec (R.B.col j) (R.B.row j))).card=3:=by
      rw [R.B.support j];fin_cases j <;> decide
    have hj:idx (Fin.castAdd 1 j)∈activeSlice R.T.rotate.rotate (Matrix.vecMulVec (R.B.col j) (R.B.row j)):=by
      rw [R.B.support j];fin_cases j <;> decide
    obtain ⟨r,hr⟩:=atom_held_left_dyad R.exact.rotate.rotate _ _ (R.B.colNZ j) (R.B.rowNZ j) hB3 _ hj
    change R.T.W (idx (Fin.castAdd 1 j))=Matrix.vecMulVec (R.B.col j) r at hr
    have hrn:r≠0:=by
      intro hz
      have hh:=minimal_U_nonzero (exact_minimal21 R.exact.rotate.rotate (by simp)) (idx (Fin.castAdd 1 j))
      exact hh (by change R.T.W _=0;rw [hr,hz,Matrix.vecMulVec_zero])
    exact outer_left_line730 _ _ _ _ (D.dNZ _) (R.A.rowNZ 0) (R.B.colNZ j) hrn
      ((D.hV _).symm.trans hr)
  have hnot:D.d 2∉Submodule.span K ({D.d 0,D.d 1}:Set (Fin 3→K)):=by
    intro hm
    obtain ⟨x,y,hxy⟩:=Submodule.mem_span_pair.mp hm
    have hh:=congrArg (dotLin (D.b 2)) hxy
    rw [map_add,map_smul,map_smul] at hh
    change x*dotProduct (D.b 2) (D.d 0)+y*dotProduct (D.b 2) (D.d 1)=dotProduct (D.b 2) (D.d 2) at hh
    rw [dotProduct_comm (D.b 2) (D.d 0),dotProduct_comm (D.b 2) (D.d 1),
      dotProduct_comm (D.b 2) (D.d 2),D.cross 0 2 (by decide),D.cross 1 2 (by decide),
      mul_zero,mul_zero,zero_add] at hh
    exact D.own 2 hh.symm
  have hout:D.d 2∉Submodule.span K ({R.B.col 0,R.B.col 1}:Set (Fin 3→K)):=by
    rw [←pair_span_lines730 _ _ _ _ (hl 0) (hl 1)]
    exact hnot
  have G:=raw730_geometry R
  have hli:=extend_two_axes730 (R.B.col 0) (R.B.col 1) (D.d 2)
    (show LinearIndependent K (![R.B.col 0,R.B.col 1]:Fin 2→Fin 3→K) by
      have he:(![R.B.col 0,R.B.col 1]:Fin 2→Fin 3→K)=R.B.col:=by funext j;fin_cases j <;> rfl
      rw [he];exact G.BcolLI) hout
  have hAnn (j:Fin 2):dotProduct (R.C.row (if j=0 then 2 else 1)) (D.d 2)=0:=by
    let k:Fin 3:=if j=0 then 2 else 1
    have hC3:(activeSlice R.T (Matrix.vecMulVec (R.C.col k) (R.C.row k))).card=3:=by
      rw [R.C.support k];fin_cases j <;> decide
    have hj:idx (Fin.castAdd 1 j)∈activeSlice R.T (Matrix.vecMulVec (R.C.col k) (R.C.row k)):=by
      rw [R.C.support k];fin_cases j <;> decide
    obtain ⟨v,hv⟩:=atom_held_right_dyad R.exact _ _ (R.C.colNZ k) (R.C.rowNZ k) hC3 _ hj
    have hvn:v≠0:=by
      intro hz
      have hn:=minimal_U_nonzero (exact_minimal21 R.exact.rotate (by simp)) (idx (Fin.castAdd 1 j))
      exact hn (by change R.T.V _=0;rw [hv,hz];simp [dyad])
    have he:K∙D.b (Fin.castAdd 1 j)=K∙R.C.row k:=
      outer_right_line730 _ _ _ _ (R.A.colNZ 0) (D.bNZ _) hvn (R.C.rowNZ k)
        ((D.hU _).symm.trans hv)
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp
      (show R.C.row k∈K∙D.b (Fin.castAdd 1 j) by rw [he];exact Submodule.mem_span_singleton_self _)
    change dotProduct (R.C.row k) (D.d 2)=0
    rw [←hc,smul_dotProduct,smul_eq_mul,dotProduct_comm (D.b _),
      D.cross 2 _ (by fin_cases j <;> decide),mul_zero]
  have h0:dotProduct (R.C.row 0) (D.d 2)≠0:=by
    intro hz
    let F:=Frame3.ofRows R.C.row G.CrowLI
    have he:F.M.mulVec (D.d 2)=0:=by
      funext i
      change dotProduct (R.C.row i) (D.d 2)=0
      fin_cases i
      · exact hz
      · exact hAnn 1
      · exact hAnn 0
    have hh:=congrArg (F.N.mulVec) he
    rw [Matrix.mulVec_mulVec,F.NM,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    exact D.dNZ 2 hh
  exact ⟨⟨D.d 2,D.dNZ 2,D.hV 2,hli,h0,hAnn 1,hAnn 0⟩⟩

#print axioms outer_left_line730
#print axioms outer_right_line730
#print axioms pair_span_lines730
#print axioms SDummy730_exists
end M3Low223
