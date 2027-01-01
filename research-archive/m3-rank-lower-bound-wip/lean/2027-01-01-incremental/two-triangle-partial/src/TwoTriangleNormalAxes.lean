import TriangularGauge

/-! Exact simultaneous physical normalization in the old two-triangle
chart. Each axis uses a triangular two-station pairing frame. There
are only three independent physical gauges, not six unrelated choices.
All normalized supports and all three exhaustive atom covers persist. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

def flip2 (j:Fin 2):Fin 2:=if j=0 then 1 else 0
@[simp] theorem flip2_flip2 (j:Fin 2):flip2 (flip2 j)=j:=by fin_cases j <;>decide

def normalA (j:Fin 2):Mat3 K:=dyad (triColStd j) (triRowStd j)
def normalB (j:Fin 2):Mat3 K:=dyad (triColStd (flip2 j)) (triRowStd (flip2 j))
def normalC (j:Fin 2):Mat3 K:=normalB j

def rotateGauge (G:Gauge3 K):Gauge3 K:=
  ⟨G.Q,G.Qi,G.S,G.Si,G.P,G.Pi,G.QQi,G.QiQ,G.SSi,G.SiS,G.PPi,G.PiP⟩

theorem gauge_Batom_old (G:Gauge3 K) (T:TTape) (H:Finset I)
    (h:CAtom (G.applyTape T).rotate.rotate H):CAtom T.rotate.rotate H:=
  (rotateGauge G).Aatom_old T.rotate H h

theorem gauge_Catom_old (G:Gauge3 K) (T:TTape) (H:Finset I)
    (h:CAtom (G.applyTape T) H):CAtom T H:=
  (rotateGauge (rotateGauge G)).Aatom_old T.rotate.rotate H h

structure TriangleNormal (F:StationFamilies I ns222) where
  T:TTape
  exact:T.BrentExact
  A_support:∀j:Fin 2,activeSlice T.rotate (normalA j)=F.supports 0 j
  B_support:∀j:Fin 2,activeSlice T.rotate.rotate (normalB j)=F.supports 1 j
  C_support:∀j:Fin 2,activeSlice T (normalC j)=F.supports 2 j
  coverA:∀G:Finset I,CAtom T.rotate G→∃j:Fin 2,F.supports 0 j=G
  coverB:∀G:Finset I,CAtom T.rotate.rotate G→∃j:Fin 2,F.supports 1 j=G
  coverC:∀G:Finset I,CAtom T G→∃j:Fin 2,F.supports 2 j=G

theorem TriangleAxes.exists_normal {F:StationFamilies I ns222} (D:TriangleAxes (K:=K) F)
    (hg:F.graph=graphTwoTriangle):Nonempty (TriangleNormal (K:=K) F):=by
  classical
  have hp00:dotProduct (D.A.row 0) (D.C.col 1)≠0:=by
    intro hz;have he:=(D.AC 0 1).mp hz;rw [hg] at he
    exact (by decide : ¬ keyEdges ns222 graphTwoTriangle 0 0 2 1=false) he
  have hp01:dotProduct (D.A.row 0) (D.C.col 0)≠0:=by
    intro hz;have he:=(D.AC 0 0).mp hz;rw [hg] at he
    exact (by decide : ¬ keyEdges ns222 graphTwoTriangle 0 0 2 0=false) he
  have hp10:dotProduct (D.A.row 1) (D.C.col 1)=0:=by rw [D.AC 1 1,hg];decide
  have hp11:dotProduct (D.A.row 1) (D.C.col 0)≠0:=by
    intro hz;have he:=(D.AC 1 0).mp hz;rw [hg] at he
    exact (by decide : ¬ keyEdges ns222 graphTwoTriangle 0 1 2 0=false) he
  have hq00:dotProduct (D.B.row 1) (D.A.col 0)≠0:=by
    intro hz;have he:=(D.BA 1 0).mp hz;rw [hg] at he
    exact (by decide : ¬ keyEdges ns222 graphTwoTriangle 1 1 0 0=false) he
  have hq01:dotProduct (D.B.row 1) (D.A.col 1)≠0:=by
    intro hz;have he:=(D.BA 1 1).mp hz;rw [hg] at he
    exact (by decide : ¬ keyEdges ns222 graphTwoTriangle 1 1 0 1=false) he
  have hq10:dotProduct (D.B.row 0) (D.A.col 0)=0:=by rw [D.BA 0 0,hg];decide
  have hq11:dotProduct (D.B.row 0) (D.A.col 1)≠0:=by
    intro hz;have he:=(D.BA 0 1).mp hz;rw [hg] at he
    exact (by decide : ¬ keyEdges ns222 graphTwoTriangle 1 0 0 1=false) he
  have hs00:dotProduct (D.C.row 1) (D.B.col 1)≠0:=by
    intro hz;have he:=(D.CB 1 1).mp hz;rw [hg] at he
    exact (by decide : ¬ keyEdges ns222 graphTwoTriangle 2 1 1 1=false) he
  have hs01:dotProduct (D.C.row 1) (D.B.col 0)≠0:=by
    intro hz;have he:=(D.CB 1 0).mp hz;rw [hg] at he
    exact (by decide : ¬ keyEdges ns222 graphTwoTriangle 2 1 1 0=false) he
  have hs10:dotProduct (D.C.row 0) (D.B.col 1)=0:=by rw [D.CB 0 1,hg];decide
  have hs11:dotProduct (D.C.row 0) (D.B.col 0)≠0:=by
    intro hz;have he:=(D.CB 0 0).mp hz;rw [hg] at he
    exact (by decide : ¬ keyEdges ns222 graphTwoTriangle 2 0 1 0=false) he
  obtain ⟨P,cp,rp,hcp,hrp,hCP,hAP⟩:=triangular_pair_gauge D.A.row (D.C.col ∘ flip2)
    hp00 hp01 hp10 hp11
  obtain ⟨Q,cq,rq,hcq,hrq,hAQ,hBQ⟩:=triangular_pair_gauge (D.B.row ∘ flip2) D.A.col
    hq00 hq01 hq10 hq11
  obtain ⟨S,cs,rs,hcs,hrs,hBS,hCS⟩:=triangular_pair_gauge (D.C.row ∘ flip2) (D.B.col ∘ flip2)
    hs00 hs01 hs10 hs11
  let G:Gauge3 K:=⟨P.M,P.N,Q.M,Q.N,S.M,S.N,P.MN,P.NM,Q.MN,Q.NM,S.MN,S.NM⟩
  have hCP' (j:Fin 2):P.M.mulVec (cp (flip2 j) • D.C.col j)=triColStd (flip2 j):=by
    simpa [Function.comp_def] using hCP (flip2 j)
  have hBQ' (j:Fin 2):Matrix.vecMul (rq (flip2 j) • D.B.row j) Q.N=triRowStd (flip2 j):=by
    simpa [Function.comp_def] using hBQ (flip2 j)
  have hBS' (j:Fin 2):S.M.mulVec (cs (flip2 j) • D.B.col j)=triColStd (flip2 j):=by
    simpa [Function.comp_def] using hBS (flip2 j)
  have hCS' (j:Fin 2):Matrix.vecMul (rs (flip2 j) • D.C.row j) S.N=triRowStd (flip2 j):=by
    simpa [Function.comp_def] using hCS (flip2 j)
  refine ⟨⟨G.applyTape D.S,G.exact D.minimal.1,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j
    calc
      _=activeSlice (G.applyTape D.S).rotate
          (dyad (G.Q.mulVec (cq j • D.A.col j)) (Matrix.vecMul (rp j • D.A.row j) G.Pi)):=by
        change _=activeSlice (G.applyTape D.S).rotate
          (dyad (Q.M.mulVec (cq j • D.A.col j)) (Matrix.vecMul (rp j • D.A.row j) P.N))
        rw [hAQ,hAP] <;>rfl
      _=activeSlice D.S.rotate (dyad (cq j • D.A.col j) (rp j • D.A.row j)):=G.matchedA ..
      _=F.supports 0 j:=(scaleOuter_support D.S.rotate _ _ _ _ (hcq j) (hrp j)).trans (D.A.support j)
  · intro j
    calc
      _=activeSlice (G.applyTape D.S).rotate.rotate
          (dyad (G.S.mulVec (cs (flip2 j) • D.B.col j)) (Matrix.vecMul (rq (flip2 j) • D.B.row j) G.Qi)):=by
        change _=activeSlice (G.applyTape D.S).rotate.rotate
          (dyad (S.M.mulVec (cs (flip2 j) • D.B.col j)) (Matrix.vecMul (rq (flip2 j) • D.B.row j) Q.N))
        rw [hBS',hBQ'] <;>rfl
      _=activeSlice D.S.rotate.rotate (dyad (cs (flip2 j) • D.B.col j) (rq (flip2 j) • D.B.row j)):=G.matchedB ..
      _=F.supports 1 j:=(scaleOuter_support D.S.rotate.rotate _ _ _ _ (hcs _) (hrq _)).trans (D.B.support j)
  · intro j
    calc
      _=activeSlice (G.applyTape D.S)
          (dyad (G.P.mulVec (cp (flip2 j) • D.C.col j)) (Matrix.vecMul (rs (flip2 j) • D.C.row j) G.Si)):=by
        change _=activeSlice (G.applyTape D.S)
          (dyad (P.M.mulVec (cp (flip2 j) • D.C.col j)) (Matrix.vecMul (rs (flip2 j) • D.C.row j) S.N))
        rw [hCP',hCS'] <;>rfl
      _=activeSlice D.S (dyad (cp (flip2 j) • D.C.col j) (rs (flip2 j) • D.C.row j)):=G.matchedC ..
      _=F.supports 2 j:=(scaleOuter_support D.S _ _ _ _ (hcp _) (hrs _)).trans (D.C.support j)
  · intro H hH;exact D.coverA H (G.Aatom_old D.S H hH)
  · intro H hH;exact D.coverB H (gauge_Batom_old G D.S H hH)
  · intro H hH;exact D.coverC H (gauge_Catom_old G D.S H hH)

#print axioms gauge_Batom_old
#print axioms gauge_Catom_old
#print axioms TriangleAxes.exists_normal
end M3TwoTriangle
