from pathlib import Path
from fractions import Fraction as Q
import sys,io
from contextlib import redirect_stdout
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f328-replay'))
with redirect_stdout(io.StringIO()):
    from check_graph_circuit_merge_and_spectator import inv,rk,tr,solve,zeros,ei,sq

def eye(n):return [ei(n,i)for i in range(n)]
def Z(m,n):return [zeros(n)for _ in range(m)]
def mm(a,b):return [[sum(x*y for x,y in zip(row,col))for col in zip(*b)]for row in a]
def mv(a,b):return [sum(x*y for x,y in zip(row,b))for row in a]
def add(a,b,sgn=1):return [[x+sgn*y for x,y in zip(row,col)]for row,col in zip(a,b)]
def scale(A,t):return [[t*x for x in a]for a in A]
def diag(c):return [[x if i==j else Q(0)for j in range(len(c))]for i,x in enumerate(c)]
def sub(A,r,c):return [[A[i][j]for j in c]for i in r]
def det(A):
    a=[row.copy()for row in A];n=len(a);d=Q(1)
    for i in range(n):
        p=next((k for k in range(i,n)if a[k][i]),None)
        if p is None:return Q(0)
        if p!=i:a[p],a[i]=a[i],a[p];d=-d
        z=a[i][i];d*=z
        for j in range(i+1,n):
            c=a[j][i]/z
            if c:
                for k in range(i+1,n):a[j][k]-=c*a[i][k]
    return d

def jordan(n,ev=0):
    A=diag([Q(ev)]*n)
    for j in range(n-1):A[j][j+1]=Q(1)
    return A

def blockdiag(X):
    dims=[len(a)for a in X];N=sum(dims)
    A=Z(N,N);row=0
    for a,d in zip(X,dims):
        for i in range(d):A[row+i][row:row+d]=a[i]
        row+=d
    return A

def norm2(A):return sum(x*x for row in A for x in row)

def cyclic_real_feedback(K,u=None):
    n=len(K)
    if u is None:
        # Deterministic vector enumeration; a cyclic fixed real chart.
        for b in range(1,2*n*n+2):
            u=[Q(b**j)for j in range(n)]
            cols=[u]
            for _ in range(1,n):cols.append(mv(K,cols[-1]))
            L=tr(cols)
            if det(L):break
        else: raise AssertionError('no cyclic row')
    else:
        cols=[u]
        for _ in range(1,n):cols.append(mv(K,cols[-1]))
        L=tr(cols)
    Li=inv(L)
    roots=[Q(j+2)for j in range(n)]
    p=[Q(1)]
    for lam in roots:
        P=zeros(len(p)+1)
        for j,x in enumerate(p): P[j]-=lam*x;P[j+1]+=x
        p=P
    Cc=Z(n,n)
    for j in range(1,n):Cc[j][j-1]=Q(1)
    for j in range(n):Cc[j][-1]=-p[j]
    C=mm(mm(L,Cc),Li)
    B=add(C,K,-1);assert rk(B)==1
    Ws=[]
    for z in roots:
        h=solve(add(C,scale(eye(n),z),-1))[1]
        assert len(h)==1;Ws.append(h[0])
    W=tr(Ws);Wi=inv(W)
    assert mm(W,Wi)==eye(n) and mm(mm(W,diag(roots)),Wi)==C
    return roots,W,Wi,B
