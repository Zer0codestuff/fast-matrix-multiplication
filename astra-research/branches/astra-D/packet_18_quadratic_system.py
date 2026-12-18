"""Finite-chart quadratic deformation equations beyond the sixteen elementary flips."""
from fractions import Fraction as Q
from itertools import product,combinations,combinations_with_replacement
from pathlib import Path
import json
import numpy as np
from packet_18_second_order import fm,arr
from packet_18_exact_infinitesimal_lifts import rational_chart,from_entries,prod,pos,mod,T,sha
from packet_18_tangent_quotient import f

def main():
    den,A=rational_chart()
    V=json.load(open('packet_18_tangent_quotient_result.json'))['extra_tangent_witnesses_mod_prime']
    sh=[len(H) for H in A[0]]
    L=pos();K=[]
    for j,k,h in L:
        U=A[j].copy();U[k]=np.zeros(sh[k],dtype=np.int64);U[k][h]=den if k==2 else 1
        K.append(prod(*U).ravel())
    H=np.array(K,dtype=np.int64).T
    X=fm(H%mod)
    J,r=X.rref()
    rr=[]
    for j in range(r):
        r0=next(i for i in range(J.ncols()) if J[j,i]);rr.append(r0)
    QQ,r2=X.transpose().rref();assert r==r2
    cc=[next(i for i in range(QQ.ncols()) if QQ[j,i]) for j in range(r)]
    A0=fm(H[np.ix_(cc,rr)]%mod);R=A0.inv()
    M=H[:,rr]%mod
    moves=[];names=[]
    for j,k in combinations(range(len(T)),2):
        w,*U=T[j];v,*W=T[k]
        for ax in range(3):
            if U[ax]!=W[ax]:continue
            for i0,j0 in ((j,k),(k,j)):
                x,*U0=T[i0];y,*V0=T[j0]
                a,b=(ax+1)%3,(ax+2)%3
                Z=[[np.zeros(n,dtype=np.int64) for n in sh] for t in T]
                for ix,h,u in ((i0,a,V0[a]),(j0,b,[-x/y*z for z in U0[b]])):
                    delta=np.array([f(z) for z in u],dtype=np.int64)
                    if h==2:
                        Z[ix][2]=delta*f(Q(T[ix][0])*den)%mod
                    else:
                        p=next(y for y,z in enumerate(A[ix][h]) if z)
                        c=int(delta[p])*pow(int(A[ix][h][p]),-1,mod)%mod
                        Z[ix][h]=(delta-c*A[ix][h])%mod
                        Z[ix][2]=c*A[ix][2]%mod
                moves.append(Z);names.append((i0,j0,ax))
    assert len(moves)==16
    for j,v in enumerate(V):
        moves.append(from_entries(v,den,A));names.append(('extra',j))
    check=np.array([[F[i][k][u]*(pow(den,-1,mod) if k==2 else 1)%mod for i,k,u in L] for F in moves])
    assert not (H@check.T%mod).any()
    assert fm(check).rank()==19
    mon=list(combinations_with_replacement(range(len(moves)),2));C=[]
    for i,j in mon:
        P=np.zeros(sh,dtype=np.int64)
        U,W=moves[i],moves[j]
        for x,V0 in enumerate(A):
            for a,b in combinations(range(3),2):
                k=3-a-b
                if U[x][a].any() and W[x][b].any():
                    F=V0.copy();F[a]=U[x][a];F[b]=W[x][b]
                    P=(P+prod(*F))%mod
                if i!=j and W[x][a].any() and U[x][b].any():
                    F=V0.copy();F[a]=W[x][a];F[b]=U[x][b]
                    P=(P+prod(*F))%mod
        C.append(P.ravel())
    A1=np.array(C,dtype=np.int64).T
    Y=arr(R*fm(A1[cc,:]%mod))
    D=(A1-M@Y)%mod
    S,s=fm(D).rref()
    rows=[]
    for i in range(s):
        row=[]
        for j,(a,b) in enumerate(mon):
            q=int(S[i,j])
            if q:row.append((a,b,q if q<=mod//2 else q-mod))
        rows.append(row);print(row,flush=True)
    obj=dict(jacobian_rank=r,modulus=mod,tangent_basis=names,quad_rank=s,quadratic_equations=rows)
    Path('packet_18_quadratic_system_result.json').write_text(json.dumps(obj,indent=2)+'\n')
    print({k:v for k,v in obj.items() if k!='quadratic_equations'},flush=True)
if __name__=='__main__':main()
