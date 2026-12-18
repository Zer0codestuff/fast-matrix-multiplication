"""Full cap64 closure, before/after the proven six-cut family, with pinned scope."""
from pathlib import Path
import sys,json,subprocess
from collections import Counter
C=Path(__file__).resolve().parent;sys.path.insert(0,str(C.parent/'astra-D'))
import audit_E_scope as D

def rank(d):
    n=2*d;return (n**3+9*n*n+17*n+12)//3
for d in range(13,65):
    n=2*d
    for s,k in [((n-5,n,n),39*d+19),((n-6,n,n),44*d+34),((n-5,n-1,n),46*d+14),((n-7,n,n),46*d+73),((n-8,n,n),49*d+118)]:
        D.put('E12-E16-C17-prior-proven-Q',s,rank(d)-k)
for v in [json.loads(l) for l in (C/'C-FMM-17-global-verification-final.jsonl').read_text().splitlines()]:
    assert v['violations']==0;D.put('C17-preexisting-verified',v['shape'],v['rank'])
def allrows():
    names=[k for k in sorted(D.tables) if 'permissive' not in k];src=''.join(f'{a} {b} {c} {v} {i+1}\n' for i,k in enumerate(names) for (a,b,c),v in D.tables[k].items());
    p=subprocess.run([str(D.HERE/'audit_E_close.run'),'64','pad','allranks'],input=src,text=True,capture_output=True,check=True);
    return {tuple(u[:3]):u[3] for u in json.loads(p.stdout)}
k=44
for d in range(11,65):
    n=2*d;D.put('C26-new-uniform-Q',(n-6,n,n),rank(d)-48*d-k)
for d in range(11,65):
    n=2*d;D.put('C27-seventh-uniform-Q',(n-7,n,n),rank(d)-54*d-66);D.put('C27-mixed-seventh-uniform-Q',(n-6,n-1,n),rank(d)-57*d-17)
before=allrows()
V={}
for f0 in sys.argv[1:]:
    for l in Path(f0).read_text().splitlines():
        x=json.loads(l);assert x['violations']==0 and x['block_trials']>=3
        h=tuple(sorted(x['shape']));V[h]=min(V.get(h,10**20),x['rank']);D.put('C28-eighth-verified-Q',h,x['rank'])
after=allrows();W=[];gain=Counter();fam=[];total=0
for s in sorted(before):
    u,v=before[s],after[s];assert v<=u
    if u==v:continue
    y=dict(format='x'.join(map(str,s)),prior=u,after=v,saving=u-v,family=s[0]+6==s[1]==s[2] and s[1]%2==0 and s[1]>=22)
    W.append(y);gain[u-v]+=1;total+=u-v
    if y['family']:fam.append(y)
Z=dict(cap=64,scope='pinned D scope Q/Z + E12–E16+C17+C26–C27 (the latest E branch artifacts are not implied)',inputs=[list(x)+[v] for x,v in V.items()],family_constant=k,total=len(W),family=fam,by_saving=dict(gain),sum_saving=total,entries=W)
(C/f'C-FMM-28-eighth-cap64-allranks.json').write_text(json.dumps(Z,indent=2)+'\n');print({q:v for q,v in Z.items() if q!='entries'},flush=True)
