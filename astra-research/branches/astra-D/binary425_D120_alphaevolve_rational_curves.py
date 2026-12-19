"""Padé recover and prove exact rational parameter identities on the rectangular tensor."""
from pathlib import Path
import itertools,json,time,sys,collections
from flint import nmod_mat,nmod_poly
D=(8,20,10);S=(0,8,28,38)
def lin(A,b,q,p):
 if not q:return [] if not any(b)else None
 R,k=nmod_mat([list(v)+[w]for v,w in zip(A,b)],p).rref()
 if k!=q:return None
 if any(R[i,i]!=1 for i in range(q)):return None
 return [int(R[i,q]) for i in range(q)]
def pade(s,p,cap=None):
 N=len(s);cap=N-5 if cap is None else cap
 for tot in range(cap+1):
  for m in range(tot+1):
   n=tot-m
   q=lin([[s[k-i] if k>=i else 0 for i in range(1,n+1)]for k in range(m+1,N)],[-s[k]%p for k in range(m+1,N)],n,p)
   if q is None:continue
   Q=nmod_poly([1]+q,p)
   y=[sum(int(Q[i])*s[k-i]for i in range(min(n,k)+1))%p for k in range(N)]
   if any(y[m+1:]):continue
   P=nmod_poly(y[:m+1],p);g=P.gcd(Q);P,Q=P//g,Q//g
   return P,Q
 return None
def lcm(U,V):return U*V//U.gcd(V)
def exact(Y,p):
    one=nmod_poly([1],p)
    DEN=[];NUM=[]
    for j in range(32):
        den=one;B=[]
        for a in range(3):
            T=Y[j*38+S[a]:j*38+S[a+1]];q0=one
            for u,v in T:q0=lcm(q0,v)
            B.append([u*(q0//v)for u,v in T]);den*=q0
        assert all(any(v for v in U)for U in B)
        NUM.append(B);DEN.append(den)
    L=one
    for v in DEN:L=lcm(L,v)
    R=[nmod_poly([],p)for j in range(1600)]
    for (U,V,W),df in zip(NUM,DEN):
        D0=L//df
        for i,u in enumerate(U):
            if not u:continue
            for j,v in enumerate(V):
                if not v:continue
                h=u*v*D0
                for k,w in enumerate(W):
                    if w:R[(i*20+j)*10+k]+=h*w
    for i in range(2):
        for j in range(4):
            for k in range(5):R[((i*4+j)*20+j*5+k)*10+k*2+i]-=L*8
    return sum(bool(x)for x in R),L.degree()
def run(path,cap=-1):
 J=json.loads(path.read_bytes());p=J['prime'];out=[]
 tag=J.get('direction_weights');name=f'binary425-D120-rational-curves-p{p}.json' if tag is None else f'binary425-D125-rational-curve-{"_".join(map(str,tag))}-p{p}.json'
 for r in J['directions']:
    t=time.time();T=r['coefficient_tapes']
    Y=[pade(list(v),p,None if cap<0 else cap) for v in zip(*T)]
    lost=sum(x is None for x in Y);print('direction',r['direction'],'order',len(T)-1,'unfit',lost,flush=True)
    if lost:continue
    e,d=exact(Y,p)
    hist=collections.Counter((u.degree(),v.degree())for u,v in Y)
    res={'direction':r['direction'],'p':p,'full_exact_error_count':e,'common_denominator_degree':d,'degree_profile':sorted((i,j,c)for(i,j),c in hist.items()),'factors':[([int(x)for x in u.coeffs()],[int(x)for x in v.coeffs()])for u,v in Y],'seconds':time.time()-t}
    print({k:v for k,v in res.items()if k!='factors'},flush=True)
    out.append(res)
    Path(name).write_text(json.dumps({'curves':out,'direction_weights':tag},separators=(',',':'))+'\n')
if __name__=='__main__':run(Path(sys.argv[1]), int(sys.argv[2]) if len(sys.argv)>2 else -1)
