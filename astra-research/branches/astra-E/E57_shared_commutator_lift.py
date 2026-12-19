"""Simultaneous low-rank coefficient lift for E36 residual commutators."""
from pathlib import Path
from random import Random
from itertools import product,combinations
import json
import numpy as np
from flint import nmod_mat
from E55_shared_commutator_images import core,P
p=Path(__file__).resolve().parent
def run():
 T=core();n=len(T);rg=Random(139871)
 rand=lambda q:[rg.randrange(-7,8)for _ in range(q)]
 def M(u):return nmod_mat([[sum(u[k]*T[k][i][j]for k in range(n))for j in range(n)]for i in range(n)],P)
 I=rand(n);Q=M(I);assert Q.det();V=Q.inv()
 C=[];R=[];Rr=[]
 for k in range(n):
    r=[I[h]if k==i else 0 for h in range(n)for i in range(n)];R.append(r);Rr.append(r)
 for zz in range(24):
    z=rand(n);A=M(z)*V
    for jj in range(24):
        u=rand(n);B=M(u)*V;D=A*B-B*A;rk=D.rank()
        if rk!=6:continue
        L,k=D.transpose().nullspace();assert k==1
        H=[int(L[i,0])for i in range(n)]
        L,k=D.nullspace();assert k==1
        Hr=[int(L[i,0])for i in range(n)]
        row0=[x*y%P for x in z for y in H];row1=[x*y%P for x in u for y in H]
        rr0=[x*y%P for x in z for y in Hr];rr1=[x*y%P for x in u for y in Hr]
        b0=len(R)+len(Rr)
        if nmod_mat(R+[row0],P).rank()>len(R):R.append(row0)
        if nmod_mat(R+[row1],P).rank()>len(R):R.append(row1)
        if nmod_mat(Rr+[rr0],P).rank()>len(Rr):Rr.append(rr0)
        if nmod_mat(Rr+[rr1],P).rank()>len(Rr):Rr.append(rr1)
        if len(R)+len(Rr)>b0:C.append(dict(anchor=z,other=u))
 L,a=nmod_mat(R,P).nullspace();H,b=nmod_mat(Rr,P).nullspace()
 def arr(L,m):
    return np.array([int(L[i,j])for i in range(n*n)for j in range(m)],dtype=np.int64).reshape(n,n,m)
 L=arr(L,a);H=arr(H,b)
 gens=[i for i in range(n)if i!=next(j for j,x in enumerate(I)if x)]
 M0=[nmod_mat(T[i],P)*V for i in gens]
 print('map spaces',a,b,flush=True)
 Mx=[];rhs=[]
 for i,j in combinations(range(len(gens)),2):
    k,h=gens[i],gens[j]
    A1=np.einsum('iA,jB->ijAB',L[h],H[k])-np.einsum('iA,jB->ijAB',L[k],H[h])
    Mx.extend((A1%P).reshape(n*n,a*b).tolist());rhs.extend(int(x)for x in (M0[i]*M0[j]-M0[j]*M0[i]).entries())
 S=nmod_mat([x+[y]for x,y in zip(Mx,rhs,strict=True)],P)
 F,r=S.rref();print('coefficient vars',a*b,'augmented equ',S.nrows(),'rank',r,'dof',a*b-r,flush=True)
 m={}
 for i in range(r):
    j=next(j for j in range(F.ncols())if F[i,j]);m[j]=i
 if a*b in m:
    print('inconsistent',flush=True)
 else:
    Z=[[int(F[m[k],a*b])if k in m else 0 for k in range(i*b,(i+1)*b)]for i in range(a)]
    print('particular lift',nmod_mat(Z,P).rank(),flush=True)
 J=dict(prime=P,I=I,map_dims=[a,b],lift_eq=S.nrows(),lift_rank=r,tests=C,inconsistent=a*b in m)
 (p/'E57-E36-commutator-lift-scout.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run()
