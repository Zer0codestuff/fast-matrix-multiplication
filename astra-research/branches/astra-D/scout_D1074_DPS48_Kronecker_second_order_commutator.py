#!/usr/bin/env python3
"""Detect the mixed second-jet commutator obstruction using factorized covectors."""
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
 P=1009;X,_,JX=raw();Y,JY=standard()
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

 Vx=JX.reshape(48,3,16,4096);Vy=JY.reshape(7,3,4,64)
 d={(a,b):F for a,b,F in delta}
 E=np.array([[0,1],[0,0]],np.int64);F=np.array([[0,0],[1,0]],np.int64);L=E@F-F@E
 W=[]
 def witness(J,y):
   Q,n=mod(J%P,P).nullspace()
   for i in range(n):
    v=np.array([int(Q[j,i])for j in range(len(y))],np.int64)
    g=int(v@y)%P
    if g:return v,g
   return None,0
 for a in (0,2):
   b=(a-1)%3;c=(a+1)%3
   z=np.zeros((4096,),np.int64)
   def partial(t,m,k):
    lo=slice(cuts[t],cuts[t+1])
    if m==a:return fac[t,m]*(d[a,k][0,lo].T@base[c][1,lo]%P)%P
    if m==b:return fac[t,m]*(base[b][0,lo].T@d[a,k][1,lo]%P)%P
    assert False
   def p3(T):return (T[0].reshape(16,1,1)*T[1].reshape(1,16,1)*T[2].reshape(1,1,16)).reshape(-1)%P
   for t in range(48):
     v=[X[t,j]for j in range(3)];w=v[:]
     v[a]=partial(t,a,0);v[b]=partial(t,b,1)
     w[a]=partial(t,a,1);w[b]=partial(t,b,0)
     z=(z+p3(v)-p3(w))%P
   XS=Vx[:,[a,b]].reshape(-1,4096);YS=Vy[:,c].reshape(-1,64)
   assert mod(XS%P,P).rank()==1536-(64 if sorted((a,b))==[0,1]else 65)
   assert mod(YS%P,P).rank()==28
   Ls=np.array([[[0,1],[0,0]],[[0,0],[1,0]],[[1,0],[0,-1]]],np.int64)
   ZZ=[]
   for M in Ls:
    zz=np.zeros((64,),np.int64)
    for i in range(7):
     q=[Y[i,j]for j in range(3)];q[a]=M@q[a]
     zz+=(q[0].reshape(4,1,1)*q[1].reshape(1,4,1)*q[2].reshape(1,1,4)).ravel()
    ZZ.append(zz)
   assert mod(np.r_[YS,ZZ]%P,P).rank()==31
   Xn,z1=witness(XS,z);assert z1
   Yn,z2=witness(YS,ZZ[-1]);assert z2
   print(a,z1,z2,flush=True)
   W.append(dict(vertex=a,outer_evaluation=z1,inner_evaluation=z2,inner_traceless_insertion_rank_mod_third=3,
         outer_covector=[]if Xn is None else [(i,int(f))for i,f in enumerate(Xn)if f],
         inner_covector=[]if Yn is None else [(i,int(f))for i,f in enumerate(Yn)if f]))
 f=Path('verify-D1074-DPS48-Kronecker-noncentral-second-order-commutator.json')
 s=json.dumps(dict(prime=P,cases=W),indent=2)+'\n';f.write_text(s);print(hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':main()
