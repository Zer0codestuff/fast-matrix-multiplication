#!/bin/zsh
set -e
for input in "$@"; do
 stem=${input%.in}
 echo "extract $stem"
 nice -n 8 ./strassen_nested_quota3_nine_d6_raw_pair_options.run strassen_nested_quota2_gauge_pair_union_m0.txt "$input" <strassen_nested_quota3_minimal_rank2_rectangle_m0.in >"$stem.tmp.raw" 2>"$stem.raw.log"
 case "$stem" in *batch1_*|*batch3_*) nice -n 8 ./strassen_nested_quota3_nine_d6_center_join_rank3pre.run "$stem.tmp.raw" strassen_nested_quota3_nine_d6_refined_rank3_masks_m0.in <strassen_nested_quota3_minimal_rank2_rectangle_m0.in >"$stem.center.txt" 2>"$stem.center.log";; esac
 case "$stem" in *batch2_*|*batch3_*) nice -n 8 ./strassen_nested_quota3_nine_d6_repeated_line_join_rank3pre.run "$stem.tmp.raw" strassen_nested_quota3_nine_d6_refined_rank3_masks_m0.in <strassen_nested_quota3_minimal_rank2_rectangle_m0.in >"$stem.line.txt" 2>"$stem.line.log";; esac
 rm "$stem.tmp.raw"
 echo "done $stem"
done
