"""Map every exact pair dependence back to its native edge/tri/boundary packet."""
from pathlib import Path
from collections import Counter
from functools import reduce
from fractions import Fraction as F
import gzip,sys,json,time
from sympy import Matrix
from install_E51_column_aggregate import load,read,norm
from E35_even_gauge_control_materialize import transfer
from audit_even_LITA_star_extra_tags import tags

def run(cert,relations):
 t0=time.monotonic();P=json.loads(Path(cert).read_text());Q=json.loads(Path(relations).read_text());n=P['shape'][0];d=n//2;A=[Matrix(Y)for Y in P['gauge']];M=[set(P[x+'_holes'])for x in 'ABC'];J,V=transfer(Path(P['source']),A,M,mapped=True);T=tuple(tags(d));
 def key(term):
    w,H=term;F0=[]
    for X in H:
        z,c=norm(X);F0.append(z);w*=c
    return w,tuple(F0)
 with gzip.open(Q['archive'],'rt')as f:S,r=load(f);U=list(map(read,f));assert r==len(V)==len(U)and len(J['source_index'])==r;assert all(key(a)==key(b)for a,b in zip(V,U,strict=True))
 D=[];n0=0
 for k,R in Q['relations'].items():
    # The current d8 pilot modifies only mode 1; preserve original index.
    assert k=='1'
    for i,sp in R:
        kk=int(k);K=[int(j)for j,x in sp]+[i];z=[(j,T[J['source_index'][j]])for j in K];cnt=dict(Counter(t[0]for q,t in z));labs=tuple(sorted({q for i,t in z for q in t[1]}));D.append(dict(mode=kk,pivot=i,native_pivot=T[J['source_index'][i]],support=len(K),families=cnt,labels=labs,terms=z));n0+=len(K)
 O=dict(raw=P['source'],projected=Q['archive'],source_relations=relations,exact_matched=len(U),relations=D,support_entries=n0,seconds=time.monotonic()-t0);f=Path(relations).name.removesuffix('.json')+'-native-packets.json';Path(f).write_text(json.dumps(O,indent=2)+'\n');print({k:v if k!='relations'else [{k:v for k,v in j.items()if k!='terms'}for j in v]for k,v in O.items()},flush=True)
if __name__=='__main__':run(*sys.argv[1:3])
