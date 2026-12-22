#!/usr/bin/env python3
"""The 15 remaining tangent directions are spanned by exact noncentral vertex arcs."""
from itertools import product
from pathlib import Path
import numpy as np,json,hashlib
from verify_D873_DPS48_full_tangent import raw,mod
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
def get_projection(x,p):
 j=next(i for i,v in enumerate(x)if v%p)
 I=np.arange(len(x));keep=I[I!=j]
 R=np.eye(len(x),dtype=np.int64)[keep]
 R[:,j]=-x[keep]*pow(int(x[j])%p,-1,p)%p
 assert not np.any((R@x)%p)
 return R
def main():
 P=1009;X,_,_=raw();Y,_=standard()
 X=X.reshape(48,3,4,4);Y=Y.reshape(7,3,2,2)
 fact0=[[get_projection(A.reshape(-1),P)for A in U]for U in X]
 fact1=[[get_projection(A.reshape(-1),P)for A in U]for U in Y]
 J=json.loads(Path('verify-D887-DPS48-five-parameter-splice.json').read_text())
 X00=[];delta=[];base=[]
 for a,V in enumerate(J['local_vertex_tapes']):
   d=dict((tuple(k),v)for k,v in J['denominators'][a])
   s=int(V['scale']);den0=d[0,0]
   def get(k):
     A=[]
     for key in ('L_channels','R_channels'):
      z=dict((tuple(h),W)for h,W in V[key]);w=np.zeros(256,np.int64)
      for j,v in z.get(k,[]):w[j]=int(v)%P
      A.append(w.reshape(64,4))
     return A
   F=np.stack(get((0,0)));v0=pow(s*den0,-1,P)
   base.append(F*v0%P)
   for b in (0,1):
     if a==1 and b==1:continue
     k=(1,int(False))if b==0 else (0,1)
     v1=(np.stack(get(k))-F*(d.get(k,0)*pow(den0,-1,P)%P))*v0%P
     delta.append((a,b,v1))
 assert len(delta)==5
 cuts=np.cumsum([0]+J['channels_per_slot'])
 fac=np.ones((48,3),np.int64)
 for t,a in product(range(48),range(3)):
   sl=slice(cuts[t],cuts[t+1]);D=base[a][0,sl].T@base[(a+1)%3][1,sl]%P
   q=next(j for j,v in enumerate(D.ravel())if v)
   k=int(X[t,a].ravel()[q])*pow(int(D.ravel()[q]),-1,P)%P
   assert k and not np.any((k*D-X[t,a])%P);fac[t,a]=k
 H0=np.array([[[0,1],[0,0]],[[0,0],[1,0]],[[1,0],[0,-1]]],np.int64)
 G=np.zeros((48,7,3,45,207),np.int16)
 E=np.eye(64,dtype=np.int64).reshape(64,8,8)
 for t,i,a in product(range(48),range(7),range(3)):
  M=np.kron(X[t,a],Y[i,a])
  a1=(a+1)%3
  def L(W):return W.reshape(-1,4,2,4,2).transpose(0,1,3,2,4).reshape(-1,16,4)
  def Q(H):return (fact0[t][a]@L(H)@fact1[i][a].T).reshape(64,45).T%P
  G[t,i,a,:,64*a:64*a+64]=Q(E@M)
  G[t,i,a,:,64*a1:64*a1+64]=Q(-M@E)
  sl=slice(cuts[t],cuts[t+1])
  for h,(v,k,F)in enumerate(delta):
    if a==v:
      D=F[0,sl].T@base[a1][1,sl]%P
      N=H0@Y[i,a]
    elif a1==v:
      D=base[a][0,sl].T@F[1,sl]%P
      N=Y[i,a]@H0
    else:continue
    V=fact0[t][a]@D.reshape(-1)%P*fac[t,a]%P
    W=N.reshape(3,4)@fact1[i][a].T%P
    G[t,i,a,:,192+3*h:195+3*h]=(V[None,:,None]*W[:,None,:]).reshape(3,45).T%P
 H=G.reshape(-1,207)
 L,r=mod(H,P).rref();assert r==150
 x=[next(k for k in range(207)if L[j,k])for j in range(r)]
 L,s=mod(H[:,x].T,P).rref();assert s==150
 y=[next(k for k in range(len(H))if L[j,k])for j in range(s)]
 d=int(mod(H[np.ix_(y,x)],P).det());assert d
 O=dict(exact_rank=r,minor_modulus=P,minor_residue=d,minor_variables=x,minor_equations=y)
 f=Path('verify-D1072-DPS48-Kronecker-noncentral-mixed-arcs-tangent.json')
 J=json.dumps(O,indent=2)+'\n';f.write_text(J)
 print(r,d,hashlib.sha256(J.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
