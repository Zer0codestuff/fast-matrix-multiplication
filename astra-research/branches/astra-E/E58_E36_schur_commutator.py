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
 if a*b in m:return
 Mpart=nmod_mat(Z,P)
 def special(L):
    U=[]
    for i in range(n):
        X,k=nmod_mat(L[i].tolist(),P).transpose().nullspace()
        U+= [[int(X[j,l])for j in range(n)]for l in range(k)]
    Q,r0=nmod_mat(U,P).rref();R=nmod_mat([[int(Q[i,j])for j in range(Q.ncols())]for i in range(r0)],P)
    Y0=[]
    for i in range(n):
        Q=(R*nmod_mat(L[i].tolist(),P))
        Y0.extend([[int(Q[j,k])for k in range(Q.ncols())]for j in range(Q.nrows())])
    ff,r1=nmod_mat(Y0,P).rref()
    alpha=[int(ff[0,i])for i in range(ff.ncols())]
    print('common dimensional',n-r0,'quotient maps',r1,flush=True)
    return alpha,r0
 x,rr=special(L);y,ss=special(H)
 def fix(v):
    if any(v[k]for k in range(a*b)if k not in m):
        v=v.copy()
    for k,i in m.items():
        z=v[k]
        if z:
          v=[(f-z*int(F[i,j]))%P for j,f in enumerate(v)]
    return not any(v)
 fx=sum(fix([y[j%b]if j//b==i else 0 for j in range(a*b)])for i in range(a))
 fy=sum(fix([x[j//b]if j%b==i else 0 for j in range(a*b)])for i in range(b))
 print('fixed external contractions',fx,fy,flush=True)
 if fx!=a or fy!=b:return
 X=nmod_mat([x],P)*Mpart;Y=Mpart*nmod_mat([[x0]for x0 in y],P);q=(X*nmod_mat([[x0]for x0 in y],P))[0,0]
 print('external scalar',q,flush=True)
 assert q
 Mres=Mpart-Y*X*pow(int(q),-1,P)
 MM=[];Pairs=list(combinations(range(len(gens)),2));Sv=nmod_mat(Mx,P)*nmod_mat([[int(z)]for z in Mres.entries()],P)
 for k,(i,j)in enumerate(Pairs):MM.append(nmod_mat(n,n,[Sv[n*n*k+r,0]for r in range(n*n)],P))
 H0=set()
 for _ in range(100):
    u,v=rand(n),rand(n);U0=nmod_mat([u],P);V0=nmod_mat([[z]for z in v],P);q0=[[0]*len(gens)for _ in gens]
    for (i,j),M0 in zip(Pairs,MM,strict=True):q0[i][j]=(U0*M0*V0)[0,0];q0[j][i]=-q0[i][j]
    k=nmod_mat(q0,P).rank();H0.add(k)
    if k>4:
      print('potential obstruction',k,u,v,flush=True)
      (p/'E58-E36-residual-rank-schur-certificate.json').write_text(json.dumps(dict(I=I,prime=P,tests=C,left_dims=[a,rr],right_dims=[b,ss],anchor_u=u,anchor_v=v),indent=2)+'\n')
      break
 print('skew ranks',sorted(H0),flush=True)
if __name__=='__main__':run()
