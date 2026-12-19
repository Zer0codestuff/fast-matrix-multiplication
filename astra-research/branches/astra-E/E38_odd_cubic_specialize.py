"""Generate and independently verify every cubic pair identity at a concrete k-shear witness."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache as memo
from itertools import product,combinations
from time import perf_counter
from math import lcm
import json,gzip,sys
from merge_weighted_pairs_exact import load,read
from E37_odd_shear_symbolic import value,eval_at
p=Path(__file__).resolve().parent
def run(path,cut):
 t0=perf_counter();tag0=json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'));tags=[(k,tuple(v),r) for k,v,r in tag0]
 with gzip.open(path,'rt') as f:
    S,n=load(f);S=list(map(int,S));T=[read(L) for L in f]
 assert len(tags)==n;d=(S[2]-1)//2;m=d-5;removed={d+j for j in cut};act=[list(range(a)) if a!=2*d-len(cut) else [i for i in range(2*d) if i not in removed] for a in S]
 def vtx(x):return x if x<4 else 4 if x==d-1 else 5 if x==d else x+2
 cut0=tuple(map(vtx,cut))
 def coord(j,k):
    n,m=S[j],S[(j+1)%3];i,k=divmod(k,m)
    def slot(i):
        r,q=divmod(i,d);return (0,5) if r==2 else (r,vtx(q))
    return slot(act[j][i]),slot(act[(j+1)%3][k])
 @memo(None)
 def raw_ratio(k):
    u,v,w=tags[k];g=u,tuple(map(vtx,v)),w;q=F(1)
    for j in (1,2):
        Q=T[k][1][j];i,c=min(Q,key=lambda q: abs(q[1]));r=eval_at(value(j,coord(j,i),g,cut0),m);assert r,(j,k,i,c,g,coord(j,i))
        h=F(int(r.numerator),int(r.denominator))/c;i,c=max(Q,key=lambda q: abs(q[1]));x=eval_at(value(j,coord(j,i),g,cut0),m)
        assert h*c==F(int(x.numerator),int(x.denominator)),(j,k,i,c,g,coord(j,i),h,x)
        q*=h
    return q
 def key(g):
    k,V,r=g;return k,min(V[i:]+V[:i] for i in range(3)) if k=='cube' else V,r
 ix={key(g):i for i,g in enumerate(tags)}
 R=json.load(open(p/'E38-odd-multishear-cubic-pair-identity.json'));U=[];rows=0
 for Q in combinations(cut,3):
    def tr(g):h,V,r=g;return key((h,tuple(Q[i] for i in V),r))
    for J in R:
        k0=ix[tr(J['pivot'])];items={ix[tr(g)]:c*raw_ratio(ix[tr(g)]) for g,c in J['terms']};r=items[k0];items={i:c/r for i,c in items.items()};Z=defaultdict(int);D=lcm(*(c.denominator for c in items.values()))
        for i,c in items.items():
            c=int(c*D)
            for (u,w),(v,z) in product(*T[i][1][1:]):Z[u*S[0]*S[2]+v]+=c*w*z
        assert not any(Z.values()),(Q,J['pivot'],sum(bool(v) for v in Z.values()))
        rows+=len(Z);U.append(dict(source_pivot=k0,source_tag=tags[k0],expanded=[[i,str(c)] for i,c in sorted(items.items())],full_pair_rows=len(Z),violations=0,modular_support=len(U)))
 (p/(Path(path).name.removesuffix('.txt.gz')+'-E38-cubic-specialized-pairs.json')).write_text(json.dumps(U,indent=2)+'\n')
 print('shape',S,'triple pivots',len(U),'exact coeff checks',rows,'time',round(perf_counter()-t0,1),flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
