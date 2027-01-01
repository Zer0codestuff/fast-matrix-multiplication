import BR09FastTableCheck3_0Pack
import BR09FastTableCheck3_14Pack
import BR09FastTableCheck3_28Pack
import BR09FastTableCheck3_42Pack
import BR09FastProject3_0Pack
import BR09FastProject3_1Pack
import BR09FastProject3_2Pack
import BR09FastProject3_3Pack
import BR09FastProject3_4Pack
import BR09LocalDAGCheck3_0Pack
import BR09LocalDAGCheck3_12Pack
import BR09LocalDAGCheck3_24Pack
import BR09LocalDAGCheck3_36Pack
import BR09LocalDAGCheck3_45Pack
import BR09LocalDAGCheck3_50Pack
import BR09FastSourceRankPack


/- SOURCE R09LocalDAGFastCover3.lean -/
namespace M3Graph.R09Loc.Case3
open Fast M3MixedLaurent
set_option maxRecDepth 100000
theorem tables_all (j:Fin 55):fastTableRowCheck case3 sparseTable3 j=true:=by
  fin_cases j
  · exact fastTable0
  · exact fastTable1
  · exact fastTable2
  · exact fastTable3
  · exact fastTable4
  · exact fastTable5
  · exact fastTable6
  · exact fastTable7
  · exact fastTable8
  · exact fastTable9
  · exact fastTable10
  · exact fastTable11
  · exact fastTable12
  · exact fastTable13
  · exact fastTable14
  · exact fastTable15
  · exact fastTable16
  · exact fastTable17
  · exact fastTable18
  · exact fastTable19
  · exact fastTable20
  · exact fastTable21
  · exact fastTable22
  · exact fastTable23
  · exact fastTable24
  · exact fastTable25
  · exact fastTable26
  · exact fastTable27
  · exact fastTable28
  · exact fastTable29
  · exact fastTable30
  · exact fastTable31
  · exact fastTable32
  · exact fastTable33
  · exact fastTable34
  · exact fastTable35
  · exact fastTable36
  · exact fastTable37
  · exact fastTable38
  · exact fastTable39
  · exact fastTable40
  · exact fastTable41
  · exact fastTable42
  · exact fastTable43
  · exact fastTable44
  · exact fastTable45
  · exact fastTable46
  · exact fastTable47
  · exact fastTable48
  · exact fastTable49
  · exact fastTable50
  · exact fastTable51
  · exact fastTable52
  · exact fastTable53
  · exact fastTable54
theorem dag_rows_all (j:Fin 55):localCheck case3 sparseTable3 localDAG3 j=true:=by
  fin_cases j
  · exact localRow0
  · exact localRow1
  · exact localRow2
  · exact localRow3
  · exact localRow4
  · exact localRow5
  · exact localRow6
  · exact localRow7
  · exact localRow8
  · exact localRow9
  · exact localRow10
  · exact localRow11
  · exact localRow12
  · exact localRow13
  · exact localRow14
  · exact localRow15
  · exact localRow16
  · exact localRow17
  · exact localRow18
  · exact localRow19
  · exact localRow20
  · exact localRow21
  · exact localRow22
  · exact localRow23
  · exact localRow24
  · exact localRow25
  · exact localRow26
  · exact localRow27
  · exact localRow28
  · exact localRow29
  · exact localRow30
  · exact localRow31
  · exact localRow32
  · exact localRow33
  · exact localRow34
  · exact localRow35
  · exact localRow36
  · exact localRow37
  · exact localRow38
  · exact localRow39
  · exact localRow40
  · exact localRow41
  · exact localRow42
  · exact localRow43
  · exact localRow44
  · exact localRow45
  · exact localRow46
  · exact localRow47
  · exact localRow48
  · exact localRow49
  · exact localRow50
  · exact localRow51
  · exact localRow52
  · exact localRow53
  · exact localRow54
theorem project_all (a:Fin 5) (b c:Fin 6):fastProjectedCell spec3 canonicalBase case3.projected a b c=true:=by
  fin_cases a
  · exact fastProject0 b c
  · exact fastProject1 b c
  · exact fastProject2 b c
  · exact fastProject3 b c
  · exact fastProject4 b c
variable {K:Type*} [Field K]
theorem exclusion (x:Fin 6→K) (hguard:∀i∈spec3.units,evalP x (factorPoly i)≠0)
    (h:RankNine (evalTensor (caseSubstitution x spec3) canonicalBase)):False:=
  fast_local_echelon_case_exclusion case3 sparseTable3 localDAG3 x hguard tables_all dag_rows_all project_all h
end M3Graph.R09Loc.Case3
#print axioms M3Graph.R09Loc.Case3.exclusion
