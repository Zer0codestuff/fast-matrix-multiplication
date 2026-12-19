"""Simultaneous factor-denominator rational recovery and exact finite field polynomial check."""
from pathlib import Path
import collections,itertools,json,sys,time
from flint import nmod_poly,nmod_mat
from binary425_D120_alphaevolve_rational_curves import exact,lin
D=[8,20,10];S=[0,8,28,38]
def fit(X,p,maxdeg):
 N=len(X[0]);active=[s for s in X if any(s)]
 if not active:return [(nmod_poly([],p),nmod_poly([1],p)) for s in X]
 # The degree is per numerator / shared denominator, not their sum.
 for cost in range(2*maxdeg+1):
  for d in range(min(cost,maxdeg)+1):
   m=cost-d
   if m>maxdeg or m>=N-1:continue
   A=[[s[k-u]if k>=u else 0 for u in range(1,d+1)]for s in active for k in range(m+1,N)]
   b=[(-s[k])%p for s in active for k in range(m+1,N)]
   if len(b)<=d:continue
   q=lin(A,b,d,p)
   if q is None:continue
   Q=nmod_poly([1]+q,p)
   Z=[]
   for s in X:
      u=[(sum(int(Q[i])*s[k-i]for i in range(min(d,k)+1)))%p for k in range(N)]
      assert not any(u[m+1:])
      P=nmod_poly(u[:m+1],p);g=P.gcd(Q);Z.append((P//g,Q//g))
   return Z
 return None
def run(path,maxdeg):
 J=json.loads(path.read_bytes());p=J['prime'];out=[]
 for r in J['directions']:
    t=time.time();T=r['coefficient_tapes'];S0=[list(v)for v in zip(*T)]
    Y=[];bad=[]
    for j in range(32):
     for i in range(3):
      X=S0[j*38+S[i]:j*38+S[i+1]]
      W=fit(X,p,maxdeg)
      if W is None:bad.append([j,i])
      else:Y.extend(W)
    if bad:
      print('direction',r['direction'],'unfit_leg_groups',len(bad),'first',bad[:5],flush=True);continue
    en,den=exact(Y,p)
    record={'direction':r['direction'],'p':p,'full_exact_error_count':en,'common_denominator_degree':den,'degree_profile':sorted((a,b,c)for(a,b),c in collections.Counter((u.degree(),v.degree())for u,v in Y).items()),'seconds':time.time()-t,'factors':[([int(u)for u in a.coeffs()],[int(v)for v in b.coeffs()])for a,b in Y]}
    out.append(record)
    print({k:v for k,v in record.items()if k!='factors'},flush=True)
 Path(path.stem.replace('formal','simultaneous-rational')+'.json').write_text(json.dumps({'curves':out,'direction_weights':J.get('direction_weights')},separators=(',',':'))+'\n')
if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]))
