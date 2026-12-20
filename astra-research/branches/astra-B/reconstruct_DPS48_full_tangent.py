"""Fix exact orbit chart from frozen anchor coordinates; reconstruct quotient tangents over Q."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from math import lcm,gcd,isqrt
from flint import nmod_mat,fmpz_mat
import sys,json,time
from slp_tools import calc,transpose,tensor_ok
from synth_DPS48_nonbaseline_two_driver import load
from projective_public import primitive

def get_data(name):
    T=load(name);Q=[calc(A)[1]for A in T]
    assert tensor_ok(Q[0],Q[1],calc(transpose(T[2]))[1])==[0,0,0]
    D0=lcm(*(x.denominator for A in Q for U in A for x in U))
    return [[[int(x*D0)for x in U]for U in A]for A in Q],D0

def physical(F):
    N=48;D=16;n=3*N*D;ii=lambda a,r,b:(a*N+r)*D+b
    A=[[0]*n for _ in range(D**3)]
    def place(a,r,b):return ii(a,r,b)
    for r in range(N):
        for i,j,k in product(range(D),repeat=3):
            X=F[0][r][i];Y=F[1][r][j];Z=F[2][r][k];R=A[(i*D+j)*D+k]
            if Y and Z:R[place(0,r,i)]=Y*Z
            if X and Z:R[place(1,r,j)]=X*Z
            if X and Y:R[place(2,r,k)]=X*Y
    G=[]
    for r in range(N):
        for a,b in ((0,1),(0,2)):
            X=[0]*n
            for i in range(D):
                X[place(a,r,i)]=F[a][r][i];X[place(b,r,i)]=-F[b][r][i]
            G.append(X)
    for phase in range(3):
        for a,b in product(range(4),repeat=2):
            X=[0]*n
            for r,h in product(range(N),range(4)):
                if phase==0:
                    X[place(0,r,4*b+h)]=F[0][r][4*a+h];X[place(2,r,4*a+h)]=-F[2][r][4*b+h]
                elif phase==1:
                    X[place(1,r,4*b+h)]=F[1][r][4*a+h];X[place(0,r,4*h+a)]=-F[0][r][4*h+b]
                else:
                    X[place(2,r,4*h+b)]=F[2][r][4*h+a];X[place(1,r,4*h+a)]=-F[1][r][4*h+b]
            G.append(X)
    return A,G,place
def froze(F0):
    p=Path('../astra-F/rank48-public/4x4x4_48_201_residual_8cube.json');J=json.loads(p.read_bytes())
    X=set()
    for p,A in enumerate(zip(*F0,strict=True)):
        if any(all(primitive(A0)[0]==primitive(list(map(F,B0)))[0]for A0,B0 in zip(A,(T[0],T[1],[T[2][(i%4)*4+i//4]for i in range(16)]),strict=True))for T in J['frozen_tensor_factorization']):X.add(p)
    assert len(X)==32
    return X
def mod_pivot(A,p):
    R,k=nmod_mat(A,p).rref();V=[next(j for j in range(len(A[0]))if R[i,j])for i in range(k)]
    return R,k,V
def frac(r,m):
    r%=m
    if not r:return F(0)
    B=isqrt(m//2);i,j=m,r;u,v=0,1
    while j>B:
        q=i//j;i,j=j,i-q*j;u,v=v,u-q*v
    if not v or abs(v)>B or gcd(j,v)!=1:raise ArithmeticError
    return F(j,v)
def run(name,*P):
    F0,D0=get_data(name);A,G,place=physical(F0);p=P[0]
    fr=froze(F0)if name=='201'else set()
    anchors=[place(a,r,next(i for i,t in enumerate(F0[a][r])if t))for a,r in product(range(2),range(48))]
    O=list(dict.fromkeys((*anchors,*(place(a,r,i)for r in sorted(fr)for a in range(3)for i in range(16)),*range(2304))))
    _,rho,V=mod_pivot([[R[i]for i in O]for R in G],p);assert rho==141
    fixed=[O[i]for i in V];free=[i for i in range(2304)if i not in fixed];assert len(free)==2163
    K=None;M=1;Z0=None;JJ=[]
    for p in P:
        t=time.monotonic();B,k,V=mod_pivot([[R[i]for i in free]for R in A],p)
        W=[i for i in range(len(free))if i not in V]
        X=[]
        for j in W:
            U=[0]*len(free);U[j]=1
            for r,i in enumerate(V):U[i]=-int(B[r,j])%p
            X.append(U)
        if Z0 is None:Z0=(V,W);K=X;M=p
        else:
            assert Z0==(V,W),(p,k);u=pow(M,-1,p)
            for R,S in zip(K,X,strict=True):
                for i,v in enumerate(R):R[i]=v+M*((S[i]-v)*u%p)
            M*=p
        JJ.append(dict(prime=p,rank=k,free=len(W),seconds=time.monotonic()-t))
        print(JJ[-1],flush=True)
    U=[]
    for R in K:
        Y=[frac(x,M)for x in R];d=lcm(*(v.denominator for v in Y));V=[0]*2304
        for i,x in zip(free,Y,strict=True):V[i]=int(x*d)
        U.append(V)
    W=fmpz_mat(A)*fmpz_mat(U).transpose()
    assert W==fmpz_mat(len(A),len(U)),('exact replay mismatch',[(i,j,int(W[i,j]))for i in range(len(A))for j in range(len(U))if W[i,j]][:10])
    S=dict(name=name,reference_common_denominator=D0,chart_fixed_indices=fixed,orbit_rank=rho,frozen_slots=sorted(fr),modular=JJ,exact_quotient_dim=len(U),verified_equations=len(A)*len(U),vectors=[[(i,str(x))for i,x in enumerate(V)if x]for V in U],scope='full exact first-order tangent chart, 96 term pivots and 45 separable ambient gauges; not all directions integrate')
    Path(f'DPS48-FULL-TANGENT-{name}-EXACT-QUOTIENT.json').write_text(json.dumps(S,indent=2)+'\n');print({k:v if k!='vectors'else [len(X)for X in v]for k,v in S.items()if k!='chart_fixed_indices'},flush=True)
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
