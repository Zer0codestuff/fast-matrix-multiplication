"""Independent exact gate-to-factor verification, no parent compiler code."""
from pathlib import Path
import json,sys,hashlib
from verify_tensor import read,check

def expand(S):
 n=S['source_inputs'];A=[[0]*n]+[[int(i==j)for j in range(n)]for i in range(n)]
 def get(q):
    assert isinstance(q,int) and abs(q)<len(A)
    return A[q] if q>=0 else [-x for x in A[-q]]
 for row in S['gates_signed_binary_adds']:
    assert len(row)==2 and all(abs(q)>0 for q in row)
    a,b=map(get,row);A.append([x+y for x,y in zip(a,b,strict=True)])
 assert len(A)==n+1+S['additions']
 return [get(q)for q in S['outputs_signed_refs']]

def run(F,O):
 B=F.read_bytes();J=json.loads(B);Z=[]
 for scheme in J['schemes']:
    name=scheme['source'];P=Path(name)
    if not P.is_file():P=F.parent/name
    A=json.loads(P.read_text())
    assert len(A['u'])==len(A['v'])==len(A['w'])==313
    S=scheme['stages'];assert [z['stage']for z in S]==[0,1,2]
    targets=[A['u'],A['v'],[list(r)for r in zip(*A['w'],strict=True)]]
    expanded=0;counts=[]
    for a,b in zip(S,targets,strict=True):
       x=expand(a);assert x==b,(name,a['stage'],len(x),len(b))
       expanded+=sum(map(len,b));counts.append(a['additions'])
    assert sum(counts)==scheme['linear_additions']
    shape,T,_,_,sha=read(P);v=check(shape,T,'ZT')
    assert v['violations']==0 and v['active_products']==313
    Z.append(dict(scheme=name,sha=sha,exact_coefficient_count=expanded,by_stage=counts,addition_gates=sum(counts),verify=v))
 out=dict(DAG_source=F.name,DAG_SHA256=hashlib.sha256(B).hexdigest(),compiled=Z)
 O.write_text(json.dumps(out,indent=2)+'\n');print([(q['scheme'],q['exact_coefficient_count'],q['by_stage'],q['addition_gates'])for q in Z],flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]))
