#!/usr/bin/env python3
"""Independent exact L-shaped rational or etale packet arc certificates near the actual accurate DPS base."""
import json,hashlib
from pathlib import Path
from sympy import Matrix,diag,zeros,symbols,Poly,factor,cancel,eye,QQ,diff
from sympy.polys.matrices import DomainMatrix
from itertools import product,combinations
import numpy as np
from verify_D873_DPS48_full_tangent import raw,mod
from scout_D1019_DPS48_packet_commutator_curves import coord

def main():
 P=json.loads(Path('scout-D1019-DPS48-packet-commutator-curves.json').read_text())
 T,sc,J=raw();A=[[Matrix(16,1,list(map(int,v))) for v in x]for x in T]
 t,s=symbols('t s')
 V=[];out=[]
 for n,p in enumerate(P):
    F=p['F'];B=p['B'];U=p['U'];o=p['mode_order'];f=p['matching'];aa=Matrix(list(map(int,p['alpha'])))
    rr=[[ -t,t/(1-2*t), t/(1-2*t),t],
        [ t,-t/(1-4*t),t/(1-4*t),t],
        [ -t,t,-t/(1+2*t),t/(1+2*t)],
        [ -t,t,-t/(1-2*t),-t/(1-2*t)]][n]
    A0,B0,C0=[Matrix.hstack(*(A[i][o[j]] for i in S))for j,S in enumerate((F+B,F+B,B+U))]
    U0=coord(A0,Matrix.hstack(*(A[i][o[0]]for i in U)))
    U1=coord(B0,Matrix.hstack(*(A[i][o[1]]for i in U)))
    W=coord(C0,Matrix.hstack(*(A[i][o[2]]for i in F)))
    Ai=diag(*aa).inv();Z=[];I0=eye(4)
    for j in range(4):
       D0=zeros(4,4);D0[j,j]=1
       for k in range(4):D0+=rr[k]*U0[4+j,k]*(U1[4:,k]*W[:4,f[k]].T)
       Z.append((D0*Ai).applyfunc(cancel))
    assert sum((aa[j]*Z[j]for j in range(4)),zeros(4,4)).applyfunc(cancel)==I0
    assert all(not any((Z[i]*Z[j]-Z[j]*Z[i]).applyfunc(cancel))for i,j in combinations(range(4),2))
    E=sum(((j+1)*aa[j]*Z[j]for j in range(4)),zeros(4,4)).applyfunc(cancel)
    char=factor((s*I0-E).det(method='domain-ge'))
    print(n,'char',char,flush=True)
    fac=Poly(char,s,domain=QQ.frac_field(t)).factor_list()[1]
    if any(f.degree()>1 for f,_ in fac):
       assert E.subs(t,0)==diag(1,2,3,4)
       Ep=E.diff(t).subs(t,0)
       SP=Matrix(4,4,lambda i,j: Ep[i,j]/(j-i)if i!=j else 0)
       # Perron frame surrogate only to order 1; true analytic eigenframe follows
       # the separated-root projector construction, independent of this shortcut.
       S0=I0+t*SP;SI0=I0-t*SP;AI=diag(*aa)
       X={i:[A[i][j] for j in o]for i in F+B+U}
       for i in range(4):
          X[F[f[i]]][1]=X[F[f[i]]][1]+rr[i]*U0[f[i],i]*X[U[i]][1]
          X[U[i]][2]=X[U[i]][2]-rr[i]*C0[:,:4]*W[:4,f[i]]
          s0=S0[:,i];c0=(SI0*AI)[i,:].T
          a0=[]
          for j in range(4):
             K0=SI0*Z[j]*S0
             assert all(cancel(K0[k,l]).diff(t).subs(t,0)==0 for k,l in product(range(4),repeat=2)if k!=l)
             a0.append(K0[i,i])
          X[B[i]]=[aa[i]*A0[:,4:]*Matrix(a0),B0[:,4:]*s0,C0[:,:4]*c0/aa[i]]
       Q=np.zeros(2304,np.int64);R=[]
       for i,X0 in X.items():
          for j,g in zip(o,X0):
             assert g.subs(t,0)==A[i][j]
             for k,v in enumerate(g):
                c=diff(v,t).subs(t,0);Q[48*i+16*j+k]=int(c.p)*pow(int(c.q),-1,1009)%1009
             R.append([i,j,list(map(str,g.diff(t).subs(t,0)))])
       assert not np.any((Q@J.astype(np.int64))%1009)
       V.append(Q)
       out.append(dict(curve=n,regular_etale=True,rational_split=False,parameter=list(map(str,rr)),charpoly=str(char),
          tangent_raw_Q=R,tangent=[(j,int(v))for j,v in enumerate(Q)if v]))
       continue
    L=sorted([-f.nth(0)/f.nth(1)for f,m in fac for i in range(m)],key=lambda z:z.subs(t,0))
    assert [int(f.subs(t,0))for f in L]==[1,2,3,4]
    S=[]
    for i,r in enumerate(L):
      v=I0[:,i]
      for j in range(4):
         if j!=i:v=((E-L[j]*I0)*v).applyfunc(cancel)
      v=(v/v[i]).applyfunc(cancel)
      assert (E*v-r*v).applyfunc(cancel)==zeros(4,1)
      S.append(v)
    S=Matrix.hstack(*S);SI=S.inv().applyfunc(cancel);assert S.subs(t,0)==I0
    AI=diag(*aa)
    if any(any((Q:= (SI*Z[j]*S).applyfunc(cancel))[k,l]for k in range(4)for l in range(4)if k!=l)for j in range(4)):raise ArithmeticError('not diagonal')
    CE=[]
    for i in range(4):
       s0=S[:,i];c0=(SI*AI)[i,:].T;a0=Matrix([(SI*Z[j]*S)[i,i] for j in range(4)])
       CE.append([q.applyfunc(cancel)for q in (aa[i]*A0[:,4:]*a0,B0[:,4:]*s0,C0[:,:4]*c0/aa[i])])
    X={i:[A[i][j] for j in o]for i in F+B+U}
    for i in range(4):
       X[F[f[i]]][1]=X[F[f[i]]][1]+rr[i]*U0[f[i],i]*X[U[i]][1]
       X[U[i]][2]=X[U[i]][2]-rr[i]*C0[:,:4]*W[:4,f[i]]
       X[B[i]]=CE[i]
    Q=np.zeros(2304,np.int64);R=[]
    for i,X0 in X.items():
      for j,g in zip(o,X0):
         assert g.subs(t,0)==A[i][j]
         for k,v in enumerate(g):
            c=diff(v,t).subs(t,0);Q[48*i+16*j+k]=int(c.p)*pow(int(c.q),-1,1009)%1009
         R.append([i,j,list(map(str,g))])
    assert not np.any((Q@J.astype(np.int64))%1009)
    V.append(Q)
    # Exact replay in 8-coordinate bases: 512 coefficients rather than 4096.
    iFs=[A0,B0,C0]
    PP=QQ.frac_field(t)
    Z0=[[PP.zero]*512 for _ in range(2)]
    for i in F+B+U:
      for r,L0 in enumerate([[A[i][k]for k in o],X[i]]):
        H0=[[PP.from_sympy(q)for q in coord(M,K)]for M,K in zip(iFs,L0)]
        for a,b,c in product(range(8),repeat=3):
           Z0[r][64*a+8*b+c]+=H0[0][a]*H0[1][b]*H0[2][c]
    assert Z0[0]==Z0[1]
    out.append(dict(curve=n,regular_etale=True,rational_split=True,parameter=list(map(str,rr)),charpoly=str(char),factors=R,coefficient_checks=512,
        tangent_support=[int(i)for i in range(48)if np.any(Q[48*i:48*i+48])],tangent=[(j,int(v))for j,v in enumerate(Q)if v]))
    print(n,'Q(t) exact',flush=True)
 if len(V)==4:
    Pm=1009;Z=[]
    for k,i in product(range(32,48),range(2)):
      z=np.zeros_like(T);z[k,i]=T[k,i];z[k,2]=-T[k,2];Z.append(z.reshape(-1))
    assert mod(np.stack(Z+V)%Pm,Pm).rank()==36
 s=json.dumps(dict(trials=out,etale_tangent_rank_four_verified_mod1009=len(V)==4),indent=2)+'\n'
 Path('verify-D1020-DPS48-four-independent-packet-arcs.json').write_text(s)
 print(hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
