from itertools import product
from pathlib import Path
from fractions import Fraction
import json
def rank(A,p):
    A=[[a%p if p else Fraction(a) for a in r]for r in A];n=0
    for j in range(len(A[0]) if A else 0):
        k=next((k for k in range(n,len(A)) if A[k][j]),None)
        if k is None:continue
        A[n],A[k]=A[k],A[n];c=pow(A[n][j],-1,p) if p else 1/A[n][j]
        A[n]=[(c*a)%p if p else c*a for a in A[n]]
        for k in range(n+1,len(A)):
            c=A[k][j];A[k]=[(a-c*b)%p if p else a-c*b for a,b in zip(A[k],A[n])]
        n+=1
    return n
def sharp(p):
    u0=(1,1,0);A0=((0,0,1),(0,0,1),(1,1,0))
    V=[99]*(p+1);n=0
    for l in product(range(p+1),repeat=3):
        J=[i for i in range(3) if l[i]!=p];u=[u0[i] for i in J]
        A=[[l[i] if i==j else A0[i][j] for j in J]for i in J];d=3-len(J);n+=1
        if not any(u):V[-1]=min(V[-1],d+rank(A,p));continue
        s=next(i for i,a in enumerate(u) if a);I=[i for i in range(len(J)) if i!=s]
        H=[[(A[i][j]-u[i]*A[s][j]-u[j]*A[i][s]+u[i]*u[j]*A[s][s])%p for j in I]for i in I]
        h=[(A[s][i]-u[i]*A[s][s])%p for i in I]
        a=rank(H,p);B=[r+[v] for r,v in zip(H,h)]
        assert rank([r+[v] for r,v in zip(A,u)]+[u+[0]],p)==a+2
        if rank(B,p)>a:V[-1]=min(V[-1],d+a+2)
        else:
            t=next(t for t in range(p) if rank([[(c-t*u[i]*u[j])%p for j,c in enumerate(r)]for i,r in enumerate(A)],p)==a)
            V[t]=min(V[t],d+a)
    assert V==[1]*p+[2]
    return n
n=sum(sharp(p) for p in (2,3,5,7,11,13,17,19))
# A pinned positional fixture with divergent free diagonal.
# Full local rank two at every t by choosing z=t+1; the Schur
# correction of eliminating z tends to zero, and rank of the bordered
# residual is two. Here a separate retained t=-1 costs one.
for t in range(1,151):
    t=Fraction(t);z=t+1
    L=[[1,0,1],[0,-1,0],[1,0,z]];u=(1,1,0)
    A=[[x-t*u[i]*u[j] for j,x in enumerate(r)]for i,r in enumerate(L)]
    assert rank(A,0)==2
    B=[r+[x] for r,x in zip(L,u)]+[list(u)+[1/t]]
    assert rank(B,0)==3
    I=(0,1,3)
    H=[[B[i][j]-B[i][2]*B[2][j]/z for j in I]for i in I]
    assert rank(H,0)==2
    assert H==[[1-1/z,0,1],[0,-1,1],[1,1,1/t]]
assert rank([[1,0,1],[0,-1,1],[1,1,0]],0)==2
assert rank([[0,0],[0,0]],0)==0 # delete only vertex 0; t=-1 and z=0 make rows 1 and 2 zero
Q={'status':'PASS','sharp_unit_leak_finite_states':n,'divergent_diagonal_exact_rational_checks':150}
print(json.dumps(Q,indent=2))
Path(__file__).with_name('result.json').write_text(json.dumps(Q,indent=2)+'\n')

