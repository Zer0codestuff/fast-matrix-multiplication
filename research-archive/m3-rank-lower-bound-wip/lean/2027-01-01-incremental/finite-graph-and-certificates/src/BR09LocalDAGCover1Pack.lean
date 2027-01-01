import B09SparseTableCheck1_0Pack
import B09SparseTableCheck1_14Pack
import B09SparseTableCheck1_28Pack
import B09SparseTableCheck1_42Pack
import B09SparseProject1_0Pack
import B09SparseProject1_2Pack
import B09SparseProject1_4Pack
import BR09LocalDAGCheck1_0Pack
import BR09LocalDAGCheck1_12Pack
import BR09LocalDAGCheck1_24Pack
import BR09LocalDAGCheck1_36Pack
import BR09LocalDAGCheck1_47Pack
import BR09LocalDAGCheck1_53Pack
import BR09LocalEchelonRankPack


/- SOURCE R09LocalDAGCover1.lean -/
namespace M3Graph.R09Loc.Case1
open Fast M3MixedLaurent
set_option maxRecDepth 100000
theorem tables_all (j:Fin 55):sparseTableRowCheck case1 sparseTable1 j=true:=by
  fin_cases j
  · exact table0
  · exact table1
  · exact table2
  · exact table3
  · exact table4
  · exact table5
  · exact table6
  · exact table7
  · exact table8
  · exact table9
  · exact table10
  · exact table11
  · exact table12
  · exact table13
  · exact table14
  · exact table15
  · exact table16
  · exact table17
  · exact table18
  · exact table19
  · exact table20
  · exact table21
  · exact table22
  · exact table23
  · exact table24
  · exact table25
  · exact table26
  · exact table27
  · exact table28
  · exact table29
  · exact table30
  · exact table31
  · exact table32
  · exact table33
  · exact table34
  · exact table35
  · exact table36
  · exact table37
  · exact table38
  · exact table39
  · exact table40
  · exact table41
  · exact table42
  · exact table43
  · exact table44
  · exact table45
  · exact table46
  · exact table47
  · exact table48
  · exact table49
  · exact table50
  · exact table51
  · exact table52
  · exact table53
  · exact table54
theorem dag_rows_all (j:Fin 55):localCheck case1 sparseTable1 localDAG1 j=true:=by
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
theorem project_all (a:Fin 5) (b c:Fin 6):projectedCell spec1 canonicalBase case1.projected a b c=true:=by
  fin_cases a
  · exact project0 b c
  · exact project1 b c
  · exact project2 b c
  · exact project3 b c
  · exact project4 b c
variable {K:Type*} [Field K]
theorem exclusion (x:Fin 6→K) (hguard:∀i∈spec1.units,evalP x (factorPoly i)≠0)
    (h:RankNine (evalTensor (caseSubstitution x spec1) canonicalBase)):False:=
  local_echelon_case_exclusion case1 sparseTable1 localDAG1 x hguard tables_all dag_rows_all project_all h
end M3Graph.R09Loc.Case1
#print axioms M3Graph.R09Loc.Case1.exclusion
