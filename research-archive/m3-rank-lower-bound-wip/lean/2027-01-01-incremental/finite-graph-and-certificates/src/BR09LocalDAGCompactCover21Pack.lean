import BR09CompactTables21_0Pack
import BR09CompactTables21_28Pack
import BR09CompactProjects21Pack
import BR09CompactDAG21_0Pack
import BR09CompactDAG21_28Pack
import BR09CompactRankPack


/- SOURCE R09LocalDAGCompactCover21.lean -/
namespace M3Graph.R09Loc.Case21
open Fast M3MixedLaurent
set_option maxRecDepth 100000
theorem tables_all (j:Fin 55):compactTableCheck case21 sparseTable21 j=true:=by
  fin_cases j
  · exact compactTable0
  · exact compactTable1
  · exact compactTable2
  · exact compactTable3
  · exact compactTable4
  · exact compactTable5
  · exact compactTable6
  · exact compactTable7
  · exact compactTable8
  · exact compactTable9
  · exact compactTable10
  · exact compactTable11
  · exact compactTable12
  · exact compactTable13
  · exact compactTable14
  · exact compactTable15
  · exact compactTable16
  · exact compactTable17
  · exact compactTable18
  · exact compactTable19
  · exact compactTable20
  · exact compactTable21
  · exact compactTable22
  · exact compactTable23
  · exact compactTable24
  · exact compactTable25
  · exact compactTable26
  · exact compactTable27
  · exact compactTable28
  · exact compactTable29
  · exact compactTable30
  · exact compactTable31
  · exact compactTable32
  · exact compactTable33
  · exact compactTable34
  · exact compactTable35
  · exact compactTable36
  · exact compactTable37
  · exact compactTable38
  · exact compactTable39
  · exact compactTable40
  · exact compactTable41
  · exact compactTable42
  · exact compactTable43
  · exact compactTable44
  · exact compactTable45
  · exact compactTable46
  · exact compactTable47
  · exact compactTable48
  · exact compactTable49
  · exact compactTable50
  · exact compactTable51
  · exact compactTable52
  · exact compactTable53
  · exact compactTable54
theorem dag_rows_all (j:Fin 55):localCheck case21 sparseTable21 localDAG21 j=true:=by
  fin_cases j
  · exact compactLocalRow0
  · exact compactLocalRow1
  · exact compactLocalRow2
  · exact compactLocalRow3
  · exact compactLocalRow4
  · exact compactLocalRow5
  · exact compactLocalRow6
  · exact compactLocalRow7
  · exact compactLocalRow8
  · exact compactLocalRow9
  · exact compactLocalRow10
  · exact compactLocalRow11
  · exact compactLocalRow12
  · exact compactLocalRow13
  · exact compactLocalRow14
  · exact compactLocalRow15
  · exact compactLocalRow16
  · exact compactLocalRow17
  · exact compactLocalRow18
  · exact compactLocalRow19
  · exact compactLocalRow20
  · exact compactLocalRow21
  · exact compactLocalRow22
  · exact compactLocalRow23
  · exact compactLocalRow24
  · exact compactLocalRow25
  · exact compactLocalRow26
  · exact compactLocalRow27
  · exact compactLocalRow28
  · exact compactLocalRow29
  · exact compactLocalRow30
  · exact compactLocalRow31
  · exact compactLocalRow32
  · exact compactLocalRow33
  · exact compactLocalRow34
  · exact compactLocalRow35
  · exact compactLocalRow36
  · exact compactLocalRow37
  · exact compactLocalRow38
  · exact compactLocalRow39
  · exact compactLocalRow40
  · exact compactLocalRow41
  · exact compactLocalRow42
  · exact compactLocalRow43
  · exact compactLocalRow44
  · exact compactLocalRow45
  · exact compactLocalRow46
  · exact compactLocalRow47
  · exact compactLocalRow48
  · exact compactLocalRow49
  · exact compactLocalRow50
  · exact compactLocalRow51
  · exact compactLocalRow52
  · exact compactLocalRow53
  · exact compactLocalRow54
theorem project_all (a:Fin 5) (b c:Fin 6):fastProjectedCell spec21 canonicalBase case21.projected a b c=true:=by
  fin_cases a
  · exact compactProject0 b c
  · exact compactProject1 b c
  · exact compactProject2 b c
  · exact compactProject3 b c
  · exact compactProject4 b c
variable {K:Type*} [Field K]
theorem exclusion (x:Fin 6→K) (hguard:∀i∈spec21.units,evalP x (factorPoly i)≠0)
    (h:RankNine (evalTensor (caseSubstitution x spec21) canonicalBase)):False:=
  compact_local_echelon_case_exclusion case21 sparseTable21 localDAG21 x hguard tables_all dag_rows_all project_all h
end M3Graph.R09Loc.Case21
#print axioms M3Graph.R09Loc.Case21.exclusion
