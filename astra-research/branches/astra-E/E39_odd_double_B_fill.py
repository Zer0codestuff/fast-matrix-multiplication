"""Exact B-axis fill after the two complementary E39 shears."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from bisect import bisect_left
from time import perf_counter
from itertools import product
import sys,json,gzip,hashlib
from merge_weighted_pairs_exact import load,read,normalize
from solve_B1_quadratic_orbit_completion import System
from scout_E28_with_B_oblique_crop import apply
p=Path(__file__).resolve().parent
def run(path,S0,S1):
 t0=perf_counter();tag0=json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'));tags=[(k,tuple(v),r) for k,v,r in tag0]
 with gzip.open(path,'rt') as f:
    S,n=load(f);S=list(map(int,S));T=[read(L) for L in f]
 assert len(tags)==n;d=(S[2]-1)//2;D=d;L=d-1;assert S==[2*d,2*d,2*d+1] and 3 in S1 and set(S1)<=set(S0)
 cuts=[tuple(d+j for j in S0),tuple(d+j for j in S1),()];dims=[S[j]-len(cuts[j]) for j in range(3)]
 def cube(V):return 'cube',min(V[i:]+V[:i] for i in range(3)),0
 def canon(g):k,v,r=g;return (k,min(v[i:]+v[:i] for i in range(3)),r) if k=='cube' else g
 idx={canon(g):i for i,g in enumerate(tags)}
 J=[cube((0,1,2))]+[cube((0,h,D)) for h in S1]
 J += [cube((0,h,j) if j else (1,h,0)) for h in S1 for j in range(d) if j not in S1 and (h,j)!=(3,2)]
 J += [cube((0,h,j)) for h in S1 for j in S1 if j!=h]
 assert len(set(J))==len(J)==d*len(S1);P=System();H0={d+h:i for i,h in enumerate(S1)}
 def proj(k,V,record=False):
    a,b=S[k],S[(k+1)%3];X,Y=cuts[k],cuts[(k+1)%3];z=dims[(k+1)%3];R=defaultdict(int);Q={}
    for i,c in V:
        u,v=divmod(i,b)
        if record and u in H0 and v<d:Q[H0[u]*d+v]=F(c)
        if v in Y:continue
        if u in X:u=d
        R[(u-bisect_left(X,u))*z+v-bisect_left(Y,v)]+=c
    return {i:F(v) for i,v in R.items() if v},Q
 for g in J:
    i=idx[g];old=T[i][1][1];R,Q=proj(1,old,True);assert R
    z,q=P.add(Q,{i:-v for i,v in R.items()},g);assert z==1,(g,z,q)
 H=P.solution(len(J));base=0;after=[];C=Counter();K=[]
 for (w,V),tag in zip(T,tags,strict=True):
    R=[];K0=[]
    for j in range(3):
        F0,F1=proj(j,V[j],j==1)
        if j==1:
            baseline_B=bool(F0)
            for i,c in F1.items():apply(H[i],c,F0)
        if F0:
            s,U=normalize(F0);w*=s;R.append(U)
        else:R.append(())
    if R[0] and baseline_B and R[2]:base+=1
    if not all(R):
        C[tag[0],tuple(j for j,r in enumerate(R) if not r)]+=1;continue
    after.append((w,R));K.append(tag)
 assert not set(map(canon,K))&set(J)
 f=p/('x'.join(map(str,dims))+f'_m{len(after)}_Q_odd_LITA_E39-double-B-fill.txt.gz');h=hashlib.sha256()
 with gzip.GzipFile(filename=str(f),mode='wb',mtime=0,compresslevel=5) as z:
    def put(b):z.write(b);h.update(b)
    put(('FMMQ1 '+' '.join(map(str,(*dims,len(after))))+'\n').encode())
    for w,V in after:
      U=[w.numerator,w.denominator]
      for Q in V:U.extend([len(Q),*(c for s in Q for c in s)])
      put((' '.join(map(str,U))+'\n').encode())
 out=dict(source=str(path),artifact=f.name,baseline_rank=base,rank=len(after),pivot_count=len(J),sha256_uncompressed=h.hexdigest(),shape=dims,cuts=[S0,S1],nonzeros=sum(map(len,H)),actual_drop_profile=[[a,b,v] for (a,b),v in sorted(C.items())],pivots=J,elapsed=perf_counter()-t0)
 (p/(f.name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(out,indent=2)+'\n');(p/(f.name.removesuffix('.txt.gz')+'-tags.json')).write_text(json.dumps(K)+'\n');print({k:v for k,v in out.items() if k not in ('pivots','actual_drop_profile')},flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),tuple(map(int,sys.argv[3].split(','))))
