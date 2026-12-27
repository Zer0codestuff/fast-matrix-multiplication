import Sp07.CertCheck
import Sp07.CertChunks.Chunk00
import Sp07.CertChunks.Chunk01
import Sp07.CertChunks.Chunk02
import Sp07.CertChunks.Chunk03
import Sp07.CertChunks.Chunk04
import Sp07.CertChunks.Chunk05
import Sp07.CertChunks.Chunk06
import Sp07.CertChunks.Chunk07
import Sp07.CertChunks.Chunk08
import Sp07.CertChunks.Chunk09
import Sp07.CertChunks.Chunk10
import Sp07.CertChunks.Chunk11
import Sp07.CertChunks.Chunk12
import Sp07.CertChunks.Chunk13
import Sp07.CertChunks.Chunk14
import Sp07.CertChunks.Chunk15
import Sp07.CertChunks.Chunk16
import Sp07.CertChunks.Chunk17
import Sp07.CertChunks.Chunk18
import Sp07.CertChunks.Chunk19
import Sp07.CertChunks.Chunk20
import Sp07.CertChunks.Chunk21
import Sp07.CertChunks.Chunk22
import Sp07.CertChunks.Chunk23
import Sp07.CertChunks.Chunk24
import Sp07.CertChunks.Chunk25
import Sp07.CertChunks.Chunk26
import Sp07.CertChunks.Chunk27
import Sp07.CertChunks.Chunk28
import Sp07.CertChunks.Chunk29
import Sp07.CertChunks.Chunk30
import Sp07.CertChunks.Chunk31
import Sp07.CertChunks.Chunk32
import Sp07.CertChunks.Chunk33
import Sp07.CertChunks.Chunk34
import Sp07.CertChunks.Chunk35
import Sp07.CertChunks.Chunk36
import Sp07.CertChunks.Chunk37
import Sp07.CertChunks.Chunk38
import Sp07.CertChunks.Chunk39
import Sp07.CertChunks.Chunk40
import Sp07.CertChunks.Chunk41
import Sp07.CertChunks.Chunk42
import Sp07.CertChunks.Chunk43
import Sp07.CertChunks.Chunk44
import Sp07.CertChunks.Chunk45
import Sp07.CertChunks.Chunk46
import Sp07.CertChunks.Chunk47
import Sp07.CertChunks.Chunk48
import Sp07.CertChunks.Chunk49
import Sp07.CertChunks.Chunk50
import Sp07.CertChunks.Chunk51
import Sp07.CertChunks.Chunk52
import Sp07.CertChunks.Chunk53
import Sp07.CertChunks.Chunk54
import Sp07.CertChunks.Chunk55
import Sp07.CertChunks.Chunk56
import Sp07.CertChunks.Chunk57
import Sp07.CertChunks.Chunk58
import Sp07.CertChunks.Chunk59
import Sp07.CertChunks.Chunk60
import Sp07.CertChunks.Chunk61
import Sp07.CertChunks.Chunk62
import Sp07.CertChunks.Chunk63

namespace Sp07.Cert

def allRows : List CertRow :=
  rows_00 ++ rows_01 ++ rows_02 ++ rows_03 ++ rows_04 ++ rows_05 ++ rows_06 ++ rows_07 ++ rows_08 ++ rows_09 ++ rows_10 ++ rows_11 ++ rows_12 ++ rows_13 ++ rows_14 ++ rows_15 ++ rows_16 ++ rows_17 ++ rows_18 ++ rows_19 ++ rows_20 ++ rows_21 ++ rows_22 ++ rows_23 ++ rows_24 ++ rows_25 ++ rows_26 ++ rows_27 ++ rows_28 ++ rows_29 ++ rows_30 ++ rows_31 ++ rows_32 ++ rows_33 ++ rows_34 ++ rows_35 ++ rows_36 ++ rows_37 ++ rows_38 ++ rows_39 ++ rows_40 ++ rows_41 ++ rows_42 ++ rows_43 ++ rows_44 ++ rows_45 ++ rows_46 ++ rows_47 ++ rows_48 ++ rows_49 ++ rows_50 ++ rows_51 ++ rows_52 ++ rows_53 ++ rows_54 ++ rows_55 ++ rows_56 ++ rows_57 ++ rows_58 ++ rows_59 ++ rows_60 ++ rows_61 ++ rows_62 ++ rows_63

abbrev finalState : CertState := state_64

theorem check_allRows : checkChunk initState allRows = some finalState := by
  unfold allRows
  have h0 : initState = state_00 := rfl
  rw [h0]
  have c0 := check_00
  have c1 := checkChunk_append_eq c0 (show checkChunk end_00 rows_01 = some end_01 from check_01)
  have c2 := checkChunk_append_eq c1 (show checkChunk end_01 rows_02 = some end_02 from check_02)
  have c3 := checkChunk_append_eq c2 (show checkChunk end_02 rows_03 = some end_03 from check_03)
  have c4 := checkChunk_append_eq c3 (show checkChunk end_03 rows_04 = some end_04 from check_04)
  have c5 := checkChunk_append_eq c4 (show checkChunk end_04 rows_05 = some end_05 from check_05)
  have c6 := checkChunk_append_eq c5 (show checkChunk end_05 rows_06 = some end_06 from check_06)
  have c7 := checkChunk_append_eq c6 (show checkChunk end_06 rows_07 = some end_07 from check_07)
  have c8 := checkChunk_append_eq c7 (show checkChunk end_07 rows_08 = some end_08 from check_08)
  have c9 := checkChunk_append_eq c8 (show checkChunk end_08 rows_09 = some end_09 from check_09)
  have c10 := checkChunk_append_eq c9 (show checkChunk end_09 rows_10 = some end_10 from check_10)
  have c11 := checkChunk_append_eq c10 (show checkChunk end_10 rows_11 = some end_11 from check_11)
  have c12 := checkChunk_append_eq c11 (show checkChunk end_11 rows_12 = some end_12 from check_12)
  have c13 := checkChunk_append_eq c12 (show checkChunk end_12 rows_13 = some end_13 from check_13)
  have c14 := checkChunk_append_eq c13 (show checkChunk end_13 rows_14 = some end_14 from check_14)
  have c15 := checkChunk_append_eq c14 (show checkChunk end_14 rows_15 = some end_15 from check_15)
  have c16 := checkChunk_append_eq c15 (show checkChunk end_15 rows_16 = some end_16 from check_16)
  have c17 := checkChunk_append_eq c16 (show checkChunk end_16 rows_17 = some end_17 from check_17)
  have c18 := checkChunk_append_eq c17 (show checkChunk end_17 rows_18 = some end_18 from check_18)
  have c19 := checkChunk_append_eq c18 (show checkChunk end_18 rows_19 = some end_19 from check_19)
  have c20 := checkChunk_append_eq c19 (show checkChunk end_19 rows_20 = some end_20 from check_20)
  have c21 := checkChunk_append_eq c20 (show checkChunk end_20 rows_21 = some end_21 from check_21)
  have c22 := checkChunk_append_eq c21 (show checkChunk end_21 rows_22 = some end_22 from check_22)
  have c23 := checkChunk_append_eq c22 (show checkChunk end_22 rows_23 = some end_23 from check_23)
  have c24 := checkChunk_append_eq c23 (show checkChunk end_23 rows_24 = some end_24 from check_24)
  have c25 := checkChunk_append_eq c24 (show checkChunk end_24 rows_25 = some end_25 from check_25)
  have c26 := checkChunk_append_eq c25 (show checkChunk end_25 rows_26 = some end_26 from check_26)
  have c27 := checkChunk_append_eq c26 (show checkChunk end_26 rows_27 = some end_27 from check_27)
  have c28 := checkChunk_append_eq c27 (show checkChunk end_27 rows_28 = some end_28 from check_28)
  have c29 := checkChunk_append_eq c28 (show checkChunk end_28 rows_29 = some end_29 from check_29)
  have c30 := checkChunk_append_eq c29 (show checkChunk end_29 rows_30 = some end_30 from check_30)
  have c31 := checkChunk_append_eq c30 (show checkChunk end_30 rows_31 = some end_31 from check_31)
  have c32 := checkChunk_append_eq c31 (show checkChunk end_31 rows_32 = some end_32 from check_32)
  have c33 := checkChunk_append_eq c32 (show checkChunk end_32 rows_33 = some end_33 from check_33)
  have c34 := checkChunk_append_eq c33 (show checkChunk end_33 rows_34 = some end_34 from check_34)
  have c35 := checkChunk_append_eq c34 (show checkChunk end_34 rows_35 = some end_35 from check_35)
  have c36 := checkChunk_append_eq c35 (show checkChunk end_35 rows_36 = some end_36 from check_36)
  have c37 := checkChunk_append_eq c36 (show checkChunk end_36 rows_37 = some end_37 from check_37)
  have c38 := checkChunk_append_eq c37 (show checkChunk end_37 rows_38 = some end_38 from check_38)
  have c39 := checkChunk_append_eq c38 (show checkChunk end_38 rows_39 = some end_39 from check_39)
  have c40 := checkChunk_append_eq c39 (show checkChunk end_39 rows_40 = some end_40 from check_40)
  have c41 := checkChunk_append_eq c40 (show checkChunk end_40 rows_41 = some end_41 from check_41)
  have c42 := checkChunk_append_eq c41 (show checkChunk end_41 rows_42 = some end_42 from check_42)
  have c43 := checkChunk_append_eq c42 (show checkChunk end_42 rows_43 = some end_43 from check_43)
  have c44 := checkChunk_append_eq c43 (show checkChunk end_43 rows_44 = some end_44 from check_44)
  have c45 := checkChunk_append_eq c44 (show checkChunk end_44 rows_45 = some end_45 from check_45)
  have c46 := checkChunk_append_eq c45 (show checkChunk end_45 rows_46 = some end_46 from check_46)
  have c47 := checkChunk_append_eq c46 (show checkChunk end_46 rows_47 = some end_47 from check_47)
  have c48 := checkChunk_append_eq c47 (show checkChunk end_47 rows_48 = some end_48 from check_48)
  have c49 := checkChunk_append_eq c48 (show checkChunk end_48 rows_49 = some end_49 from check_49)
  have c50 := checkChunk_append_eq c49 (show checkChunk end_49 rows_50 = some end_50 from check_50)
  have c51 := checkChunk_append_eq c50 (show checkChunk end_50 rows_51 = some end_51 from check_51)
  have c52 := checkChunk_append_eq c51 (show checkChunk end_51 rows_52 = some end_52 from check_52)
  have c53 := checkChunk_append_eq c52 (show checkChunk end_52 rows_53 = some end_53 from check_53)
  have c54 := checkChunk_append_eq c53 (show checkChunk end_53 rows_54 = some end_54 from check_54)
  have c55 := checkChunk_append_eq c54 (show checkChunk end_54 rows_55 = some end_55 from check_55)
  have c56 := checkChunk_append_eq c55 (show checkChunk end_55 rows_56 = some end_56 from check_56)
  have c57 := checkChunk_append_eq c56 (show checkChunk end_56 rows_57 = some end_57 from check_57)
  have c58 := checkChunk_append_eq c57 (show checkChunk end_57 rows_58 = some end_58 from check_58)
  have c59 := checkChunk_append_eq c58 (show checkChunk end_58 rows_59 = some end_59 from check_59)
  have c60 := checkChunk_append_eq c59 (show checkChunk end_59 rows_60 = some end_60 from check_60)
  have c61 := checkChunk_append_eq c60 (show checkChunk end_60 rows_61 = some end_61 from check_61)
  have c62 := checkChunk_append_eq c61 (show checkChunk end_61 rows_62 = some end_62 from check_62)
  have c63 := checkChunk_append_eq c62 (show checkChunk end_62 rows_63 = some finalState from check_63)
  exact c63

end Sp07.Cert
