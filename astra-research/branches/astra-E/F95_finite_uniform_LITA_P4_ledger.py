"""Matched dynamic prices of ordinary vs one-leg vs uniform even LITA P4 grouping."""
from pathlib import Path
from itertools import product
import bisect, json,sys,time
from functools import cache
p=Path(__file__).parent

def run(c,nmax):
 TAB=p.parent/'astra-D'/'audit_E_F12_homogeneous_cap96.txt'; Q=[(a,b,d)for a in range(1,97)for b in range(a,97)for d in range(b,97)];R0=dict(zip(Q,map(int,TAB.read_text().split()),strict=True));t=time.perf_counter()
 # Restrict auxiliary exact family applications to user-public LITA source n<=32 for the stated scan.
 seed=[(n,(n**3+9*n*n+17*n+12)//3,(n//2)*(n//2-1)-1)for n in range(8,33,2)]
 @cache
 def price(K,mode):
    B=R0.get(K,K[0]*K[1]*K[2]);op=None
    V=K[0]*K[1]*K[2]
    for N,R,m in seed:
       P=tuple((a+N-1)//N for a in K)
       if P==K or max(P)<=1:continue # direct scalar leaf already in palette at these sizes
       x=price(P,mode)[0]
       q=[tuple(sorted(a*(2 if i==j else 1)for i,a in enumerate(P)))for j in range(3)]
       if mode:
          z=[max(0,2*x-price(h,mode)[0])if h[0]*h[1]*h[2]<V else 0 for h in q]
          if mode==1:C=3*m*max(z)
          else:C=m*sum(max(z[j],sum(z[k]for k in range(3)if k!=j))for j in range(3))
       else:z=[0]*3;C=0
       y=R*x-C
       if y<B:B=y;op=[N,R,m,P,x,q,z,C]
    return B,op
 S=[];U=[]
 for n in range(20,nmax+1):
    for k in (n,n+1,n+max(1,n//8),n+max(1,n//4)):
       for j in (n,n+max(1,n//7),n+max(1,n//3)):
          Q0=tuple(sorted((n,j,k)));a,_=price(Q0,0);b,_=price(Q0,1);c,path=price(Q0,2);assert c<=b<=a
          if c<b:S.append((b-c,a-b,Q0,a,b,c,path))
          if a>c:U.append((a-c,b-c,Q0,a,b,c,path))
 W=dict(cap=nmax,table='D F12 homogeneous cap96 matched',scoped_shapes=len({(*sorted((n,j,k)),)for n in range(20,nmax+1)for k in (n,n+1,n+max(1,n//8),n+max(1,n//4))for j in (n,n+max(1,n//7),n+max(1,n//3))}),cache=list(price.cache_info()),new_against_single_mode=len({w[2]for w in S}),new_against_ungrouped=len({w[2]for w in U}),best_rank_gain_over_single_leg=sorted(set_gain(S),reverse=True)[:40],best_total_relative=sorted(set_gain(U),key=lambda z:(z[0]/z[3],z[0]),reverse=True)[:40],secs=time.perf_counter()-t)
 (p/f'F95-FINITE-UNIFORM-LITA-P4-MATCHED-cap{nmax}.json').write_text(json.dumps(W,indent=2)+'\n');print({k:v if not isinstance(v,list)else v[:3]for k,v in W.items()},flush=True)

def set_gain(T):
   Z={t[2]:t for t in T};return list(Z.values())
if __name__=='__main__':run(96,int(sys.argv[1]))
