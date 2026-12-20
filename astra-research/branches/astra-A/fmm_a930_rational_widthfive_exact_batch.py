"""Enumerate exact batch retractions separately from the slower Horn closures."""
import collections,json
from pathlib import Path
exec(Path('fmm_a851_rational_helper_additivity.py').read_text().split('out={}')[0])
F=Path('FMM-A927-rational-double-cover-h5-complete.log').read_text().splitlines();assert F[-1].startswith('FINAL complete')
H=[tuple(map(int,x.split()[1:]))for x in F if x.startswith('candidate ')];assert len(H)==395
out=collections.defaultdict(list)
for S0 in H:
    z=batch(S0);d=[rank0(C[k][i]for i in S0)for k in range(3)]
    out['batch'if z else 'open'].append(dict(helpers=S0,quotient_ranks=d,certificate=z))
for K,Z in out.items():print(K,len(Z),dict(collections.Counter(tuple(q['quotient_ranks'])for q in Z)),flush=True)
f=Path('FMM-A930-rational-widthfive-exact-batch.json')
with f.open('x')as file:json.dump(out,file,indent=2);file.write('\n')
