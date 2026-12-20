"""All exact coefficient equations for the E35 two-potential logical invariance."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from fractions import Fraction as F
from math import lcm
import sys,json,time
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace
from complete_fmm_crop import rows


def directions(d):
 m=2*d
 P=[{}]+[{i-1:F(1)}for i in range(1,d+1)]
 Q=[dict(P[i],**{})for i in range(d+1)]
 for i in range(d):Q[i][d+i]=F(1);Q[d][d+i]=F(1,d-2)
 def diff(A,B):return tuple((i,F(A.get(i,0)-B.get(i,0)))for i in sorted(A.keys()|B.keys())if A.get(i,0)!=B.get(i,0))
 return {(b,i,j):diff(*[(P[i],P[j]),(Q[j],P[i]),(P[j],Q[i]),(Q[i],Q[j])][b])for b,i,j in product(range(4),range(d+1),range(d+1))}

def data(d,mode=2,defect=True,tuned=True):
 n=2*d+1;P,Q=rebase(n);Fill,S=explicit_completion(n,tuple(range(int(defect))));K=raw_module(n,False);tags=tuple(t for _,A in trace(K,d)for t in A);Ds=[]
 for k in range(3):
    g=(2*d,directions(d),'coherent')if k==mode else None
    X,Y=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=tuned,fused=False,ghost=g,free_gamma=k==mode);assert len(Y)==len(tags);Ds.append((X,Y))
 return tuple(S),tags,Ds

def certify(d,k,defect=True,tuned=True):
 t0=time.monotonic();S,tags,T=data(d,k,defect,tuned);K=[S[i]*S[(i+1)%3]for i in range(3)];a=(k+1)%3;b=(k+2)%3;m=2*d+1
 D=[]
 for i,(X,Y)in enumerate(T):
    f=rows(X);R=[]
    for t in Y:
      H=tuple((j-K[i],v)for j,v in sorted(f(t).items())if j>=K[i])if i==k else tuple(f(t).items());R.append(H)
    Q=lcm(*(c.denominator for H in R for j,c in H));D.append([tuple((j,int(c*Q))for j,c in H)for H in R]);print('expanded',d,k,i,'den',Q,flush=True)
 residual=[{}for _ in range(m)];touched=0;weights=[]
 for A,B,H in zip(D[a],D[b],D[k],strict=True):
    if H and A and B:
      touched+=len(A)*len(B)*len(H);weights.append(len(H))
      for i,u in A:
        for j,v in B:
          h=i*K[b]+j;w=u*v
          for g,z in H:
            R=residual[g];r=R.get(h,0)+w*z
            if r:R[h]=r
            else:R.pop(h,None)
 invalid=[(i,len(H),list(H.items())[:3])for i,H in enumerate(residual)if H]
 P=dict(d=d,shape=S,phase=k,defect=defect,tuned=tuned,potential_directions=m,verified_exact=not invalid,invalid=invalid,trilinear_contributions=touched,derivative_active_rank_terms=len(weights),max_directions_per_term=max(weights,default=0),seconds=time.monotonic()-t0,
    scope='all rational coefficients of each additive potential direction in one mode, other two fixed; no assumption of integrability across multiple simultaneous modes')
 path=Path(f'B-E35-LOGICAL-POTENTIALS-EXACT-d{d}-leg{k}-defect{int(defect)}'+('' if tuned else '-untuned')+'.json');path.write_text(json.dumps(P,indent=2)+'\n');print(P,flush=True);return P
if __name__=='__main__':certify(int(sys.argv[1]),int(sys.argv[2]),2 if '--two-defects' in sys.argv else int('--raw-full' not in sys.argv),'--untuned' not in sys.argv)
