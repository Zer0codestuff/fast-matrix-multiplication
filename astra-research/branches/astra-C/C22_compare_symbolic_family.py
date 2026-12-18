"""Root-scope E/D cap64 comparator for the new rational family, preserving pinned inputs."""
from pathlib import Path
import sys,json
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
T=[(2*d-6,2*d,2*d) for d in range(11,33)];base=D.run(64,'Q/Z',True,True,T)
k=int(sys.argv[1]);
if k not in (40,42,44):raise ValueError(k)
for d in range(11,65):
    n=2*d;D.put('C26-new-uniform-Q',(n-6,n,n),rank(d)-48*d-k)
after=D.run(64,'Q/Z',True,True,T);out=[]
for d,t in zip(range(11,33),T,strict=True):
    p='x'.join(map(str,t));old=base['result'][p]['rank'];new=after['result'][p]['rank'];out.append(dict(d=d,format=p,prior=old,proven_family=rank(d)-48*d-k,updated_closure=new,saving=old-new))
(C/f'C-FMM-26-cap64-uniform-k{k}.json').write_text(json.dumps(dict(comparator='D cap64 Q/Z with padding, local/pinned sources, C17 and E12–E16',rows=out),indent=2)+'\n');print([(u['format'],u['saving']) for u in out if u['saving']],flush=True)
