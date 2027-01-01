import BR09OldPrepackMatchE0Pack
import BR09OldPrepackMatchE5Pack
import BR09OldPrepackMatchE10Pack
import BR09OldPrepackMatchE15Pack
import BR09OldPrepackMatchE20Pack
import BR09OldPrepackMatchE25Pack
import BR09OldPrepackMatchE30Pack
import BR09OldPrepackMatchE35Pack
import BR09OldPrepackMatchE40Pack
import BR09OldPrepackMatchE45Pack
import BR09OldPrepackMatchE50Pack
import BR09OldPrepackMatchE55Pack


/- SOURCE R09OldPrepackEAll.lean -/
namespace M3Graph.R09
open M3MixedLaurent
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem preE_all (i:Fin 60):prepackRow oldDAGRows oldEP i=true:=by
  fin_cases i
  · exact preE0
  · exact preE1
  · exact preE2
  · exact preE3
  · exact preE4
  · exact preE5
  · exact preE6
  · exact preE7
  · exact preE8
  · exact preE9
  · exact preE10
  · exact preE11
  · exact preE12
  · exact preE13
  · exact preE14
  · exact preE15
  · exact preE16
  · exact preE17
  · exact preE18
  · exact preE19
  · exact preE20
  · exact preE21
  · exact preE22
  · exact preE23
  · exact preE24
  · exact preE25
  · exact preE26
  · exact preE27
  · exact preE28
  · exact preE29
  · exact preE30
  · exact preE31
  · exact preE32
  · exact preE33
  · exact preE34
  · exact preE35
  · exact preE36
  · exact preE37
  · exact preE38
  · exact preE39
  · exact preE40
  · exact preE41
  · exact preE42
  · exact preE43
  · exact preE44
  · exact preE45
  · exact preE46
  · exact preE47
  · exact preE48
  · exact preE49
  · exact preE50
  · exact preE51
  · exact preE52
  · exact preE53
  · exact preE54
  · exact preE55
  · exact preE56
  · exact preE57
  · exact preE58
  · exact preE59
end M3Graph.R09
