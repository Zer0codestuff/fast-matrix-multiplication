"""Specialize the raw orbit candidate coefficients; independently verify before any product drop."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache as memo
from itertools import product
from time import perf_counter
from math import lcm
import sys,json,gzip
from merge_weighted_pairs_exact import load,read
from E37_odd_shear_symbolic import value,eval_at
p=Path(__file__).resolve().parent
def run(path,recipes):
 t0=perf_counter();tag0=json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'));tags=[(k,tuple(v),r) for k,v,r in tag0]
 with gzip.open(path,'rt') as f:
    S,n=load(f);S=list(map(int,S));T=[read(L) for L in f]
 assert len(tags)==n;d=(S[2]-1)//2;m=d-5;t=d-2
 def vtx(x):return x if x<4 else 4 if x==d-1 else 5 if x==d else x+2
 def coord(j,k):
    n,m=S[j],S[(j+1)%3];i,k=divmod(k,m)
    def slot(i,w):
        i+=int(w==2*d-1 and i>=d+3);r,q=divmod(i,d);return (0,5) if r==2 else (r,vtx(q))
    return slot(i,n),slot(k,m)
 @memo(None)
 def raw_ratio(k):
    u,v,w=tags[k];g=u,tuple(map(vtx,v)),w;q=F(1)
    for j in (1,2):
        Q=T[k][1][j];i,c=min(Q,key=lambda q: abs(q[1]));r=eval_at(value(j,coord(j,i),g),m);assert r,(j,k,i,c,g,coord(j,i))
        h=F(int(r.numerator),int(r.denominator))/c;i,c=max(Q,key=lambda q: abs(q[1]));x=eval_at(value(j,coord(j,i),g),m)
        assert h*c==F(int(x.numerator),int(x.denominator)),(j,k,i,c,g,coord(j,i),h,x)
        q*=h
    return q
 def rat(c):
    w=F(c);a=abs(w)
    T0={F(1):F(1),F(2):F(2),F(7):F(t,2),F(14):F(t),F(28):F(2*t),F(182):F(t*(t-1)),F(91):F(t*(t-1),2),F(196,53):F(t*t,4*t-3)}
    return T0[a]*(1 if w>0 else -1)
 U=[]
 for q in json.load(open(recipes)):
    f=q['relation'];coeffs={(k,tuple(v),s):rat(u) for (k,v,s),u in q['coefficients']};anchor=4 if f==4 else None;fixed=set(range(4))|{d-1,d}|({anchor} if anchor is not None else set())
    def pat(g):
        h,V,k=g
        def canon(V):
            S={};return tuple(vtx(i) if i in fixed else S.setdefault(i,8+len(S)) for i in V)
        return h,min(canon(V[j:]+V[:j]) for j in range(3)) if h=='cube' else canon(V),k
    expansion={}
    for i,g in enumerate(tags):
        v=coeffs.get(pat(g))
        if v:
            expansion[i]=v*raw_ratio(i)
    assert expansion
    k0=next(i for i in expansion if tags[i]==({0:('cube',(0,3,d),0),1:('vert',(1,),5),3:('vert',(d-1,),5),4:('vert',(4,),5)}[f]))
    div=expansion[k0];expansion={i:c/div for i,c in expansion.items()};Z=defaultdict(int);D=lcm(*(c.denominator for c in expansion.values()))
    for i,c in expansion.items():
      c=int(c*D)
      for (u,w),(v,z) in product(*T[i][1][1:]):Z[u*S[0]*S[2]+v]+=c*w*z
    assert not any(Z.values()),(d,f,len(expansion),sum(bool(v) for v in Z.values()))
    print('d',d,'family',f,'expanded',len(expansion),'rows',len(Z),'sec',round(perf_counter()-t0,1),flush=True)
    U.append(dict(modular_support=f,source_tag=tags[k0],source_pivot=k0,expanded=[[i,str(c)] for i,c in expansion.items()],full_pair_rows=len(Z),violations=0))
 (p/(Path(path).name.removesuffix('.txt.gz')+'-E37-raw-pair-specialized.json')).write_text(json.dumps(U,indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]))
