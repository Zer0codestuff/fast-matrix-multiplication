"""Both sides: same ordinary closure on E50 frozen inputs and explicit exact recipe bounds."""
from pathlib import Path
import json,sys,subprocess,time
here=Path(__file__).resolve().parent
E=here.parent/'astra-E';N=96
MODE='expanded_astra'
G=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
rank={k:int(r)for k,r in zip(G,(E/f'E48-rank-table-{MODE}-adaptive-cap{N}.txt').read_text().split(),strict=True)}
def overlay(z):
 for k,r in z:rank[k]=min(rank[k],r)
overlay((tuple(z['shape']),z['gauged'])for z in json.loads((E/f'E48-gauged-outer-{MODE}-cap{N}.json').read_text())['winners'])
overlay((tuple(z[:3]),z[4])for z in json.loads((E/f'E49-strassen-unbalanced-{MODE}-d10-cap{N}.json').read_text())['winners'])
overlay((tuple(z['shape']),z['gauged'])for z in json.loads((E/f'E50-all-unbalanced-outer-{MODE}-d5-cap{N}.json').read_text())['winners'])
base=rank.copy()
wins={}
for p in sys.argv[1:]:
 for z in json.loads(Path(p).read_text())['winners']:
    k=tuple(z['shape'])
    if k not in wins or z['new']<wins[k]['new']:wins[k]=z

def run(X):
 S=''.join(f'{a} {b} {c} {v} 1\n'for (a,b,c),v in X.items())
 p=subprocess.run([str(here/'audit_E_close.run'),'96','pad','allranks'],input=S,text=True,stdout=subprocess.PIPE,check=True)
 return {tuple(r[:3]):r[3]for r in json.loads(p.stdout)}
t=time.perf_counter();A=run(base);overlay((k,z['new'])for k,z in wins.items());B=run(rank)
W=[(A[k]-B[k],k,A[k],B[k],k in wins and B[k]==wins[k]['new'])for k in G if A[k]>B[k]]
assert all(A[k]>=B[k]for k in G)
W.sort(reverse=True)
q=(48,63,75)
R=dict(candidate_shapes=len(wins),direct=sum(z[-1]for z in W),improved=len(W),sum_savings=sum(z[0]for z in W),anchor=dict(shape=q,two_level_closed=A[q],multilevel_closed=B[q],witness=wins[q]['new']),improvements=W,seconds=time.perf_counter()-t)
Path('audit_D41_matched_ordinary_closure_result.json').write_text(json.dumps(R,indent=2)+'\n')
print({k:v if k!='improvements'else v[:10]for k,v in R.items()},flush=True)
