#!/bin/zsh
set -eu
N=strassen_nested_quota4_ten_d6_s11
for row in ${(f)"$(python3 -B -c "import json; C=json.load(open('${N}_any_triple_schedule_m0.json')); print('\n'.join(' '.join(map(str,r[:4])) for r in C))")"}; do
 z=(${=row})
 B=${N}_any_triple_${z[1]}
 printf '%s start %s\n' "$(date +%Y-%m-%dT%H:%M:%S%z)" "${z[*]}"
 ./strassen_nested_quota4_ten_d6_s11_any_triple_tiles.run "${B}_m0.in" strassen_nested_inner_output_kernel_m0.in ${z[2]} ${z[3]} ${z[4]} < strassen_nested_quota3_minimal_rank2_rectangle_m0.in > "${B}_m0.txt" 2> "${B}_m0.log"
 python3 -B "${N}_any_triple_embeddings_prep.py" "${z[1]}" 2> "${B}_embeddings_m0_prep.log"
 ./strassen_nested_quota4_ten_d6_s11_any_triple_embeddings.run < "${B}_embeddings_m0.in" > "${B}_embeddings_m0.txt" 2> "${B}_embeddings_m0.log"
 printf '%s finished %s\n' "$(date +%Y-%m-%dT%H:%M:%S%z)" "${z[*]}"
done
