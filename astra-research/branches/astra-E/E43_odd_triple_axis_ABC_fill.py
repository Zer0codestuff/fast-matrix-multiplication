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
def run(path,S0,S1,S2):
 t0=perf_counter();tag0=json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'));tags=[(k,tuple(v),r) for k,v,r in tag0]
 with gzip.open(path,'rt') as f:
    S,n=load(f);S=list(map(int,S));T=[read(L) for L in f]
 assert len(tags)==n;d=S[0]//2;D=d;L=d-1;assert S[:2]==[2*d,2*d] and S[2] in (2*d,2*d+1) and S[2]==2*d+1 and 3 in S1 and set(S2)<=set(S1)<=set(S0)
 cuts=[tuple(d+j for j in S0),tuple(d+j for j in S1),tuple(d+j for j in S2)];dims=[S[j]-len(cuts[j]) for j in range(3)]
 def cube(V):return 'cube',min(V[i:]+V[:i] for i in range(3)),0
 def canon(g):k,v,r=g;return (k,min(v[i:]+v[:i] for i in range(3)),r) if k=='cube' else g
 idx={canon(g):i for i,g in enumerate(tags)}
 JB=[cube((1,2,L))]+[cube((1,h,D)) for h in S1]
 V=[cube((2,h,j) if j in (0,1) else (1,h,j)) for h in S1 for j in range(d) if j not in S1]
 V += [cube((1,h,j)) for h in S1 for j in S1 if j!=h]
 JB += V+[(k,V,1) for k,V,r in V]
 JB += [('tri',(0,h,1),0) for h in S1 if h!=3]
 JB += [('column',(h,0),1) for h in S1]
 JA=[cube((0,1,2))]+[cube((0,h,D)) for h in S0]
 JA += [cube((0,h,j) if j else (1,h,0)) for h in S0 for j in range(d) if j not in S0 and (h,j) not in ((3,2),(3,0))]
 JA += [cube((0,h,j)) for h in S0 for j in S0 if j!=h and h!=3]
 assert len(set(JA))==len(JA)==len(S0)*(d-1)
 assert len(set(JB))==len(JB)==len(S1)*S[2] and not set(JA)&set(JB)
 JC=[cube((0,2,L))]+[cube((L,h,D)) for h in S2]
 JC += [cube((2,h,j) if j==L else (L,h,j)) for h in S2 for j in range(d) if j not in S2 and (h,j) not in ((3,2),(3,0))]
 JC += [cube((L,h,j)) for h in S2 for j in S2 if j!=h and h!=3]
 assert len(set(JC))==len(JC)==len(S2)*(d-1) and not set(JC)&(set(JA)|set(JB))
 P=[System(),System(),System()];I0={d+h:i for i,h in enumerate(S0)};I1={d+h:i for i,h in enumerate(S1)};I2={d+h:i for i,h in enumerate(S2)}
 def proj(k,V,record=False):
    a,b=S[k],S[(k+1)%3];X,Y=cuts[k],cuts[(k+1)%3];z=dims[(k+1)%3];R=defaultdict(int);Q={};H0=(I0,I1,I2)[k]
    for i,c in V:
        u,v=divmod(i,b)
        if k==1 and v in Y:
            if u==v and u in Y:
                for q in (u-d,d-1,2*d):R[(u-d)*z+q-bisect_left(Y,q)]-=c
            continue
        if record and u in H0 and (k==1 or v<d):Q[H0[u]*(z if k==1 else d)+v-(bisect_left(Y,v) if k==1 else 0)]=F(c)
        if v in Y:continue
        if u in X:u=d
        R[(u-bisect_left(X,u))*z+v-bisect_left(Y,v)]+=c
    return {i:F(v) for i,v in R.items() if v},Q
 for k,V,I in ((0,S0,I0),(2,S2,I2)):
  for h in V:
    a=I[d+3]*d;b=I[d+h]*d
    Q={a:F(1),a+2:F(-1)} if h==3 else {a+h:F(1),b+h:F(-1),b+2:F(1),a+2:F(-1)}
    assert P[k].add(Q,{},('protected',h))[0]==1
 JB0=[]
 for k,J in enumerate((JA,JB,JC)):
    for g in J:
      i=idx[g];old=T[i][1][k];R,Q=proj(k,old,True);assert R
      z,q=P[k].add(Q,{i:-v for i,v in R.items()},g);
      if k!=1:assert z==1,(g,z,q)
      elif z==1:JB0.append(g)
 JB=JB0;assert len(JB)==len(S1)*dims[2]
 H=[P[0].solution(len(S0)*d),P[1].solution(len(S1)*dims[2]),P[2].solution(len(S2)*d)]
 base=0;after=[];C=Counter();K=[]
 for (w,V),tag in zip(T,tags,strict=True):
    R=[];K0=[]
    for j in range(3):
        F0,F1=proj(j,V[j],True);K0.append(bool(F0))
        if True:
            for i,c in F1.items():apply(H[j][i],c,F0)
        if F0:
            s,U=normalize(F0);w*=s;R.append(U)
        else:R.append(())
    if all(K0):base+=1
    if not all(R):
        C[tag[0],tuple(j for j,r in enumerate(R) if not r)]+=1;continue
    after.append((w,R));K.append(tag)
 J=JA+JB+JC;assert not set(map(canon,K))&set(J)
 f=p/('x'.join(map(str,dims))+f'_m{len(after)}_Q_odd_LITA_E43-triple-axis-ABC-fill.txt.gz');h=hashlib.sha256()
 with gzip.GzipFile(filename=str(f),mode='wb',mtime=0,compresslevel=5) as z:
    def put(b):z.write(b);h.update(b)
    put(('FMMQ1 '+' '.join(map(str,(*dims,len(after))))+'\n').encode())
    for w,V in after:
      U=[w.numerator,w.denominator]
      for Q in V:U.extend([len(Q),*(c for s in Q for c in s)])
      put((' '.join(map(str,U))+'\n').encode())
 out=dict(source=str(path),artifact=f.name,baseline_rank=base,rank=len(after),pivot_count=len(J),sha256_uncompressed=h.hexdigest(),shape=dims,cuts=[S0,S1,S2],nonzeros=sum(len(q) for V in H for q in V),actual_drop_profile=[[a,b,v] for (a,b),v in sorted(C.items())],pivots=J,fill_maps=[[[[i,str(c)] for i,c in sorted(q.items())] for q in V] for V in H],elapsed=perf_counter()-t0)
 (p/(f.name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(out,indent=2)+'\n');(p/(f.name.removesuffix('.txt.gz')+'-tags.json')).write_text(json.dumps(K)+'\n');print({k:v for k,v in out.items() if k not in ('pivots','actual_drop_profile','fill_maps')},flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),tuple(map(int,sys.argv[3].split(','))),tuple(map(int,sys.argv[4].split(','))))
