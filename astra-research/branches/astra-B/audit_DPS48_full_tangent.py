"""Full ordinary Jacobian versus separable GL(4)^3 and term scaling."""
from pathlib import Path
from itertools import product
from flint import nmod_mat
import sys,json,time
from slp_tools import calc,transpose,tensor_ok
from synth_DPS48_nonbaseline_two_driver import load

def run(name,P):
    T=load(name);Q=[calc(A)[1]for A in T]
    assert tensor_ok(Q[0],Q[1],calc(transpose(T[2]))[1])==[0,0,0]
    N=48;D=16;F=[[[int(a.numerator)*pow(int(a.denominator),-1,P)%P for a in b]for b in A]for A in Q]
    n=3*N*D;ii=lambda a,r,b:(a*N+r)*D+b
    A=[[0]*n for _ in range(D**3)]
    def place(a,r,b):return ii(a,r,b)
    for r in range(N):
        for i,j,k in product(range(D),repeat=3):
            X=F[0][r][i];Y=F[1][r][j];Z=F[2][r][k];R=A[(i*D+j)*D+k]
            if Y and Z:R[place(0,r,i)]=Y*Z%P
            if X and Z:R[place(1,r,j)]=X*Z%P
            if X and Y:R[place(2,r,k)]=X*Y%P
    G=[]
    for r in range(N):
        for a,b in ((0,1),(0,2)):
            X=[0]*n
            for i in range(D):
                X[place(a,r,i)]=F[a][r][i]
                X[place(b,r,i)]=-F[b][r][i]%P
            G.append(X)
    for phase in range(3):
        for a,b in product(range(4),repeat=2):
            X=[0]*n
            for r,h in product(range(N),range(4)):
                if phase==0:
                    X[place(0,r,4*b+h)]=F[0][r][4*a+h]
                    X[place(2,r,4*a+h)]=-F[2][r][4*b+h]%P
                elif phase==1:
                    X[place(1,r,4*b+h)]=F[1][r][4*a+h]
                    X[place(0,r,4*h+a)]=-F[0][r][4*h+b]%P
                else:
                    X[place(2,r,4*h+b)]=F[2][r][4*h+a]
                    X[place(1,r,4*h+a)]=-F[1][r][4*h+b]%P
            G.append(X)
    B=nmod_mat(A,P);A=None
    C=nmod_mat(G,P).transpose()
    Z=B*C
    assert Z==nmod_mat(D**3,len(G),P),(name,P,[(i,j,int(Z[i,j]))for i in range(D**3)for j in range(len(G))if Z[i,j]][:10])
    orb=C.rank();ker=n-B.rank()
    S=dict(name=name,prime=P,rows=D**3,columns=n,nullity=ker,isotopy_scaling_span=orb,excess=ker-orb,scope='whole first-order exact rank-48 identity chart, normalized standard basis factors; over Q/C kernel dimension <= modular kernel, symmetry rank >= modular symmetry rank')
    Path(f'DPS48-FULL-TANGENT-{name}-p{P}.json').write_text(json.dumps(S,indent=2)+'\n');print(S,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521)
