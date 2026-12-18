"""One-result incremental closure from 9124, after the 26 C17 inputs."""
import csv,json,sys
from pathlib import Path
from lita_exact_block_rank import BASE,OLD
sys.path.insert(0,str(OLD))
from benchmarks import read_snapshot,close,fmt
from derived import leaves

S,_,date=read_snapshot()
O={tuple(map(int,a['format'].split('x'))):int(a['products']) for a in csv.DictReader(open(OLD/'results.csv'))}
for a in [json.loads(s) for s in (BASE/'C-FMM-17-global-verification-final.jsonl').read_text().splitlines()]:
 assert a['violations']==0
 k=tuple(a['shape']);O[k]=min(a['rank'],O.get(k,10**20))
verified=json.loads((BASE/'C-FMM-23-9124-verified.jsonl').read_text());assert verified['violations']==0
k=tuple(verified['shape']);v=verified['rank'];A,_=close({**S,'previous':O});B,p=close({**S,'previous':O,'double_boundary':{k:v}})
D=[dict(shape=list(q),old=A[q],new=B[q],improvement=A[q]-B[q],via=p[q],leaves=leaves(q,p,[])) for q in sorted(A) if B[q]<A[q]]
print(date, 'main', A[k],B[k], 'formats',len(D),flush=True)
with (BASE/'C-FMM-23-9124-incremental-closure.json').open('x') as out:json.dump(dict(date=date,old_direct=A[k],new_direct=B[k],formats_changed=len(D),changes=D),out,indent=2);out.write('\n')
