"""Exact coarse tensor reduction for opposite two masked cells."""
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product,permutations
from pathlib import Path
import json,time,sys
from E35_logical_potential_merge_search import compressed
from install_E51_column_aggregate import normalize
from replay_E35_Cstar_nonlocal_bulk_physical import term
import materialize_B_E35_76_nested_public_leaves as B

S=3,2,2;M=({1},set(),{1});M2=({1},{2},{1});M3=({1},{3},{1})
def verify(U,M=M):
    T=defaultdict(F)
    for w,Q in U:
        for a,b,c in product(*Q):
            T[a[0],b[0],c[0]]+=w*a[1]*b[1]*c[1]
    V={(i*2+j,j*2+k,k*3+i):1 for i,j,k in product(*map(range,S))if i*2+j not in M[0] and j*2+k not in M[1] and k*3+i not in M[2]}
    assert {q:z for q,z in T.items()if z}==V
    return len(V)

def lookup(R):
    p=Path('../../../.local/ref/renew/solven.json');C=json.loads(p.read_bytes())['schemes'];O=[];X=set()
    for c in C:
        if c.get('rank',10000)>R or tuple(sorted(c['format']))!=(2,2,3) or c.get('border') or c.get('commutative') or not c.get('multiplications')or not set(c.get('fields',[]))&{'Q','Z','ZT'}:continue
        try:T=B.orient(B.cat(c['file']),S)
        except (ValueError,TypeError,AssertionError):continue
        try:B.cert(*T)
        except AssertionError:continue
        q=tuple(sorted((w,tuple(tuple(V)for V in Q))for w,Q in T[1]))
        if q in X:continue
        X.add(q);O.append((c['file'],T[1]))
    return O

def transforms(n):
    from sympy import eye
    A=eye(n);A0=[A]
    for i,j in permutations(range(n),2):
        for s in (-1,1):
            X=A.copy();X[i,j]=s;A0.append(X)
    if n==2:
        for u,v in ((1,1),(-1,1),(1,-1)):
            for a in range(2):
                U=A.copy();U[a,a]=0;U[a,1-a]=u;U[1-a,a]=v;A0.append(U)
    L=[]
    for A in A0:
        X=A.inv()
        L.append(([[int(c) for c in V]for V in X.tolist()],[[int(c) for c in V]for V in A.tolist()]))
    return L

def gauge(U,A,ms):
    Z=[]
    for w,R in U:
        H=[]
        for k,X in enumerate(R):
            h=(k+1)%3;a,b=S[k],S[h];L=A[k][0];P=A[h][1];T=defaultdict(F)
            for i,c in X:
                u,v=divmod(i,b)
                for x,y in product(range(a),range(b)):
                    z=x*b+y
                    if z not in ms[k] and (q:=L[x][u]*P[v][y]):T[z]+=q*c
            H.append({i:x for i,x in T.items()if x})
            if not H[-1]:break
        else:Z.append(term(H,w))
    return Z

def run(R=12):
    tt=time.monotonic();L=lookup(R);M0=transforms(3);M1=transforms(2);P=[];best=[10**9]*3;count=0
    for s,U0 in L:
        for pi in range(6):
            J=list(permutations(range(3)))[pi]
            U=[]
            for w,Z in U0:U.append((w,(tuple(sorted((J[i//2]*2+i%2,c)for i,c in Z[0])),Z[1],tuple(sorted((i//3*3+J[i%3],c)for i,c in Z[2])))))
            for q,v,Y in product(range(len(M0)),range(len(M1)),range(len(M1))):
              A=(M0[q],M1[v],M1[Y])
              for j,ms in enumerate((M,M2,M3)):
                U1=gauge(U,A,ms);Z,steps=compressed(U1)
                count+=1
                if len(Z)>=best[j]:continue
                n=verify(Z,ms);best[j]=len(Z)
                W=dict(rank=len(Z),old_dense=n,scheme=s,perm=J,shear=(q,v,Y),with_B=None if j==0 else next(iter(ms[1])),live=len(U1),compression=steps,terms=Z)
                P.append(W);print({k:v for k,v in W.items()if k!='terms'},flush=True)
    T=dict(best=best,checked=count,sources=[s for s,U in L],wins=P,seconds=time.monotonic()-tt,scope='exact Q coarse tensors; two complementary missing A and C cells; optional additional B10 or B11 zero. Other macro sizes and complete mask problem not thereby bounded.')
    Path('B-E35-OPPOSITE-COARSE-MACRO-RANK-SCOUT.json').write_text(json.dumps(T,indent=2,default=str)+'\n');print({k:v for k,v in T.items()if k!='wins'},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 12)
