"""Recover raw orbit coefficients before verifying them symbolically."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product
from time import perf_counter
from functools import lru_cache as memo
import sys,json,gzip
from merge_weighted_pairs_exact import load,read,normalize
from E37_odd_shear_symbolic import value,eval_at,z,coords
p=Path(__file__).resolve().parent
def run(path,relations,ids):
 t0=perf_counter();tag0=json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'));tags=[(k,tuple(v),r) for k,v,r in tag0]
 with gzip.open(path,'rt') as f:
    S,n=load(f);S=list(map(int,S));T=[read(L) for L in f]
 assert len(tags)==n;d=(S[2]-1)//2;m=d-5
 def vert(x):return x if x<4 else 4 if x==d-1 else 5 if x==d else x+2
 def coord(j,k):
    n,m=S[j],S[(j+1)%3];i,k=divmod(k,m)
    def slot(i,w):
        i+=int(w==2*d-1 and i>=d+3);r,q=divmod(i,d);return (0,5) if r==2 else (r,vert(q))
    return slot(i,n),slot(k,m)
 @memo(None)
 def raw_ratio(k):
    u,v,w=tags[k];g=u,tuple(map(vert,v)),w
    t=F(1)
    for j in (1,2):
        Q=T[k][1][j]
        i,c=min(Q,key=lambda q: abs(q[1]))
        r=eval_at(value(j,coord(j,i),g),m);assert r,(j,k,i,c,g,coord(j,i))
        h=F(int(r.numerator),int(r.denominator))/c
        i,c=max(Q,key=lambda q: abs(q[1]))
        x=eval_at(value(j,coord(j,i),g),m);assert h*c==F(int(x.numerator),int(x.denominator)),(j,k,i,c,g,coord(j,i),h,x)
        t*=h
    return t
 J=json.load(open(relations));U=[];scout=[q for q in J if q['modular_support'] in ids]
 for q in scout:
    r=q['source_pivot'];fam=q['modular_support'];W={int(i):F(c) for i,c in q['expanded']};coeff={};anchor=q['source_tag'][1][0] if q['source_tag'][0]=='vert' else None;fixed=set(range(4))|{d-1,d}|({anchor} if anchor is not None else set())
    def pat(g):
        h,V,k=g
        def canon(V):
            S={};return tuple(vert(i) if i in fixed else S.setdefault(i,8+len(S)) for i in V)
        return h,min(canon(V[j:]+V[:j]) for j in range(3)) if h=='cube' else canon(V),k
    for i,c in W.items():
        a=pat(tags[i]);v=c*raw_ratio(r)/raw_ratio(i)
        assert coeff.setdefault(a,v)==v,(i,r,a,coeff[a],v)
    H0=dict(relation=fam,pivot=pat(tags[r]),mark_actual=anchor,mark_symbol=vert(anchor) if anchor not in (None,d-1,d) else None,coefficients=[[k,str(v)] for k,v in sorted(coeff.items())]);U.append(H0)
    print(fam,'orbits',len(coeff),'coeff counts',Counter(map(str,coeff.values())),'pivot',H0['pivot'],'el',round(perf_counter()-t0,1),flush=True)
    (p/f'E37-odd-shear-orient-raw-coeffs-d{d}.json').write_text(json.dumps(U,indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]),set(map(int,sys.argv[3].split(','))))
