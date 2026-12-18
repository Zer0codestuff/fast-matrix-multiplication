"""Compare fully verified inputs to the already-improved C17 local closure."""
import csv,json,sys
from pathlib import Path
from lita_exact_block_rank import BASE,OLD
sys.path.insert(0,str(OLD))
from benchmarks import read_snapshot,close
from derived import leaves
S,_,date=read_snapshot()
O={tuple(map(int,a['format'].split('x'))):int(a['products']) for a in csv.DictReader(open(OLD/'results.csv'))}
for a in [json.loads(s) for s in (BASE/'C-FMM-17-global-verification-final.jsonl').read_text().splitlines()]:
 assert a['violations']==0
 k=tuple(a['shape']);O[k]=min(a['rank'],O.get(k,10**20))
V={}
for f in sys.argv[2:]:
 for l in Path(f).read_text().splitlines():
  v=json.loads(l);assert v['violations']==0 and v['block_trials']>=3;k=tuple(v['shape']);V[k]=min(V.get(k,10**20),int(v['rank']))
A,_=close({**S,'previous':O});B,p=close({**S,'previous':O,'new_exact':V});D=[dict(shape=list(q),old=A[q],new=B[q],improvement=A[q]-B[q],via=p[q],leaves=leaves(q,p,[])) for q in sorted(A) if B[q]<A[q]]
report=dict(date=date,files=sys.argv[2:],input=[dict(shape=list(k),old=A[k],rank=V[k],new=B[k]) for k in sorted(V)],formats_changed=len(D),changes=D)
with (BASE/f'C-FMM-25-closure-{sys.argv[1]}.json').open('x') as out:json.dump(report,out,indent=2);out.write('\n')
print(report,flush=True)
