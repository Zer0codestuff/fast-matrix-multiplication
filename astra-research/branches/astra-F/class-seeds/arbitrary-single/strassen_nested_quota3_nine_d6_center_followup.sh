#!/bin/zsh
set -e
stem="$1"
nice -n 8 ./strassen_nested_quota3_nine_d6_raw_pair_options.run strassen_nested_quota2_gauge_pair_union_m0.txt "${stem}_m0.in" <strassen_nested_quota3_minimal_rank2_rectangle_m0.in >"${stem}_raw_m0.txt" 2>"${stem}_raw_m0.log"
nice -n 8 ./strassen_nested_quota3_nine_d6_center_template_rank3pre.run "${stem}_raw_m0.txt" strassen_nested_quota3_nine_d6_refined_rank3_masks_m0.in <strassen_nested_quota3_minimal_rank2_rectangle_m0.in >"${stem}_template_m0.txt" 2>"${stem}_template_m0.log"
nice -n 8 python3 -B strassen_nested_quota3_nine_d6_center_chain_exact.py --templates "${stem}_template_m0.txt" --out "${stem}_chain_m0.json" --bounds strassen_nested_quota3_nine_d6_incidence_embeddings_rank4_line_m0.txt >"${stem}_chain_m0.log" 2>&1
python3 -B strassen_nested_quota3_nine_d6_center_followup.py "$stem"
if [[ -s "${stem}_square_m0.in" ]]; then
 python3 -B strassen_nested_quota3_anchor_orbits.py --cases "${stem}_square_anchors_m0.in" --out "${stem}_square_anchor_reps_m0"
 nice -n 8 ./strassen_nested_quota3_rank3_anchored_pilot.run strassen_nested_quota3_rank3_outer_profile_all_r1.txt strassen_nested_quota3_rank3_outer_profile_all_r2.txt strassen_nested_quota3_rank3_outer_profile_all_r3.txt "${stem}_square_anchor_reps_m0.in" 1000000000 <strassen_nested_quota3_minimal_rank2_rectangle_m0.in >"${stem}_square_anchor_reps_m0.txt" 2>"${stem}_square_anchor_reps_m0.log"
 nice -n 8 ./strassen_nested_quota3_nine_d6_center_square.run strassen_nested_quota2_gauge_pair_union_m0.txt "${stem}_square_m0.in" "${stem}_square_anchor_reps_m0.txt" "${stem}_square_anchor_reps_m0.log" strassen_nested_quota3_rank2_once_relaxed_m0.txt "${stem}_square_anchor_reps_m0.trans" <strassen_nested_quota3_minimal_rank2_rectangle_m0.in >"${stem}_square_m0.txt" 2>"${stem}_square_m0.log"
fi
