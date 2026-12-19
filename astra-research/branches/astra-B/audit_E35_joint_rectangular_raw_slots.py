"""Independent normalized raw-slot identity audit for E35 A/B rectangular cohorts."""
from pathlib import Path
from itertools import product
import json,gzip,sys
from install_E51_column_aggregate import load,read,norm
from scout_band_hole_rankone import factor

def run(names):
 J=[]
 for name in names:
    p=Path(name)
    Q=json.loads(p.with_name(p.name.removesuffix('.txt.gz')+'-tags.json').read_text());I={(k,tuple(v),r):j for j,(k,v,r)in enumerate(Q)}
    with gzip.open(p,'rt')as f:S,r=load(f);U=tuple(read(l)for l in f)
    d=S[0]//2;L=d-1;X=2*d;n=X+1;assert S==(X,n,n)
    def rho(i):return {i:1} if i<L else {j:(1 if j==L else -1)for j in range(d)}
    def g(h):return dict((k,1)for k in (h,L,X))
    def adds(A,B):return {k:A.get(k,0)+B.get(k,0)for k in A.keys()|B.keys()}
    def N(W):return norm(tuple(sorted((k,x)for k,x in W.items()if x)))[0]
    def eq(k,t,left,right):
        i=I[t];Z=factor(U[i][1][k],n);assert Z==(N(left),N(right)),(d,k,t,Z,N(left),N(right));return i
    counts=[0,0];active=[set(),set()]
    for k in (0,1):
        Ss=(set(range(d))-{3}) if not k else (set(range(d-1))-{3});e=(6,9)if not k else(8,11);v=(1,3)if not k else(0,5);b=27 if not k else 26
        for h in Ss:
            G=g(h);R=rho(h)
            for i in range(d):
                if i==h:continue
                for s,W in zip(e,(rho(i),adds(rho(i),R)),strict=True):active[k].add(eq(k,('edge',(i,h),s),W,G))
            for s in v:active[k].add(eq(k,('vert',(h,),s),R,G))
            active[k].add(eq(k,('boundary',(h,),b),{L:1} if not k else {L:1,X:-1},G))
        counts[k]=len(active[k]);assert counts[k]==len(Ss)*(2*d+1)
    assert not active[0]&active[1]
    J.append(dict(source=p.name,d=d,rank=r,raw_checked=counts,scope='direct normalized rank-one ray equality all ordinary eligible tagged factors'))
    print(J[-1],flush=True)
 Path('B-E35-JOINT-RECTANGULAR-RAW-SLOTS.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1:])
