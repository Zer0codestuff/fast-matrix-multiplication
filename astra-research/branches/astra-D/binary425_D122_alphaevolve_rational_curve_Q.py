"""Lift the modular rational curve with simple denominators and verify over Q exactly."""
from pathlib import Path
import collections,json,math,sys,itertools
from flint import fmpz_poly
from binary425_D116_alphaevolve_jacobian_orbit import Z,S
P=Path('binary425-D120-rational-curves-p101.json');Q=Path('binary425-D117-alphaevolve-exact-transverse-tangent.json')
K=json.loads(Q.read_bytes());R=json.loads(P.read_bytes())['curves'];n=len(R)
def center(x,p):return x if x<=p//2 else x-p
def strip(v):
 while v and not v[-1]:v.pop()
 return v
def lcm(U,V):
 # All source denominator polynomials use primitive constant 1 and the GCD is normalized by FLINT.
 X=U*V//U.gcd(V)
 if X[0]==-1:X=-X
 assert X[0]==1
 return X
def exact(Y):
    one=fmpz_poly([1]);DEN=[];NUM=[]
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
    R=[fmpz_poly([])for j in range(1600)]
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
def run():
  start=[x for t in Z for g in t for x in g];out=[]
  for r in R:
    q=r['direction'];p=r['p'];first=[0]*1216
    for j,x in K['primitive_Q_basis'][q]:first[j]=x
    Y=[]
    for i,(u,v) in enumerate(r['factors']):
     u=[center(x,p)for x in u];v=[center(x,p)for x in v]
     assert v and v[0]==1
     if len(u)>0:u[0]=start[i]
     else:assert start[i]==0
     if len(u)>1:u[1]=first[i]+(v[1] if len(v)>1 else 0)*start[i]
     else:assert first[i]+(v[1] if len(v)>1 else 0)*start[i]==0
     assert [x%p for x in u]==r['factors'][i][0]
     Y.append((fmpz_poly(u),fmpz_poly(v)))
    e,d=exact(Y)
    print(q,'exact errors',e,'den degree',d,flush=True)
    if not e:
      out.append({'direction':q,'source_rank32_exact':True,'target_shape':[2,4,5],'entry_normalization_divide_every_factor_by':2,'common_denominator_degree':d,'factors':[([int(x)for x in u.coeffs()],[int(x)for x in v.coeffs()])for u,v in Y]})
  Path('binary425-D122-rational-curves-exact-Q.json').write_text(json.dumps({'curves':out},separators=(',',':'))+'\n')
if __name__=='__main__':run()
