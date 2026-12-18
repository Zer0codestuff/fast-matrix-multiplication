import json,sys
from pathlib import Path
from math import isqrt
mode=sys.argv[1];p=int(sys.argv[2]);assert all(p%q for q in range(2,isqrt(p)+1))
if mode=='marked':from scout_marked_orbit_pair_kernel import reads,coords,one
else:from scout_global_orbit_pair_kernel import reads,coords,one
Q,S=reads(27,'49x54x53_m60290_Q_pairmerged');out=[one(1,Q,coords(27,S),p)]
Path(f'{mode}-orbit-pair-kernel-d27-{p}.json').write_text(json.dumps(out,indent=2));print(p,out[0]['nullity'])
