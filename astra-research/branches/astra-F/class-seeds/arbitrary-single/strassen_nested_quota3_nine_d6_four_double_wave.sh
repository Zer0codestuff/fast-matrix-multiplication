#!/bin/zsh
set -e
for f in "$@"; do
 s=${f%_m0.in}
 echo "start $s"
 nice -n 8 ./strassen_nested_quota3_nine_d6_raw_pair_options.run strassen_nested_quota2_gauge_pair_union_m0.txt "$f" <strassen_nested_quota3_minimal_rank2_rectangle_m0.in >"${s}_raw_m0.txt" 2>"${s}_raw_m0.log"
 nice -n 8 ./strassen_nested_quota3_nine_d6_center_template.run "${s}_raw_m0.txt" <strassen_nested_quota3_minimal_rank2_rectangle_m0.in >"${s}_template_m0.txt" 2>"${s}_template_m0.log"
 nice -n 8 ./strassen_nested_quota3_nine_d6_repeated_line_template.run "${s}_raw_m0.txt" strassen_nested_quota3_nine_d6_refined_rank3_masks_m0.in <strassen_nested_quota3_minimal_rank2_rectangle_m0.in >"${s}_line_m0.txt" 2>"${s}_line_m0.log"
 nice -n 8 python3 -B strassen_nested_quota3_nine_d6_four_double_join.py "$s" >"${s}_four_double_m0.log" 2>&1
 echo "done $s"
done
