from pathlib import Path
from itertools import product
from math import comb
import sys,json,ast
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *
A=ast.parse((branch/'f349-replay/verify_simplex_grid_and_syzygies.py').read_text())
A.body=[f for f in A.body if isinstance(f,ast.FunctionDef)and
        f.name in ('degset','diag_move','rkmod')]
exec(compile(A,'f349-testhelpers','exec'),globals())

def shift(S,j):
    n=len(S);idx={x:i for i,x in enumerate(S)}
    X=Z(n,n)
    for k,b in enumerate(S):
        y=diag_move(b,j,1)
        if y in idx:X[idx[y]][k]=Q(1)
    return X

def span_check(q,dd):
    As=[degset(q,d)for d in dd];n=sum(len(x)for x in As)
    B=[blockdiag([shift(S,j)for S in As])for j in range(q)]
    H=[sum((X[i]for X in B),[])for i in range(n)]
    K=solve([row for X in B for row in X])[1]
    KC=tr(K);assert rk([h+k for h,k in zip(H,KC)])==rk(H)
    hh=sum(comb(d+q-1,q-1)for d in dd)
    assert len(K)==hh and rk(H)==n-len(dd)
    for zs in [tuple(Q(i+1) for i in range(q)),tuple(Q((i+1)**2)for i in range(q))]:
        X=Z(n,n)
        for z,Bj in zip(zs,B):X=add(X,scale(Bj,z))
        assert rk(X)==n-hh
    return dict(q=q,degrees=dd,dimension=n,maxrank=n-hh,lower=n+hh)

def binary_rank(rows):
    d={}
    for v in rows:
        x=sum(int(a)%2<<i for i,a in enumerate(v))
        while x:
            k=x.bit_length()-1
            if k not in d:d[k]=x;break
            x^=d[k]
    return len(d)

def stretch(L,d):
    S=[(i,j)for j in range(d+1)for i in range(L*(d+1-j))]
    X,Y=shift(S,0),shift(S,1);n=len(S);assert n==L*comb(d+2,2)
    assert rk(X)==n-d-1
    assert rk(X+Y)==n-d-1
    assert rk([x+y for x,y in zip(X,Y)])==n-1
    for z in [Q(-3),Q(0),Q(1),Q(2)]:
        M=add(scale(X,z),Y)
        ls=[[(-z)**j if i+j==e else Q(0)for i,j in S]for e in range(d+1)]
        assert not any(map(any,mm(ls,M))) and rk(ls)==d+1
        if z:
            assert rk(M)==n-d-1
    ind=[]
    for h in range(1,d+3):
        J=Z(n*h,n*h)
        for i in range(h):
            for k in range(n):J[i*n+k][i*n:i*n+n]=Y[k]
            if i+1<h:
                for k in range(n):J[(i+1)*n+k][i*n:i*n+n]=X[k]
        pred=h*(d+1)+sum((L-1)*min(h,j)for j in range(1,d+2))
        rr=binary_rank(J)
        assert n*h-rr==pred
        if h*n<=80:
            assert n*h-rk(J)==pred
            assert n*h-rkmod([list(map(int,a))for a in J],3)==pred
        ind.append(dict(jet_order=h,jet_matrix=n*h,cokernel=pred))
    return dict(L=L,d=d,D=n,pencil_exact=n-1+d*(L-1),jets=ind,regular_lengths=[j for j in range(1,d+2)for _ in range(L-1)])
sp=[span_check(q,d)for q,d in [(2,[1,2]),(2,[2,3,4]),(3,[1,2]),(3,[1,3]),(2,[2,2,2])]]
ss=[stretch(L,d)for L,d in [(1,3),(2,1),(3,2),(4,1),(3,3),(4,4)]]
ans=dict(status='PASS',direct_sum=sp,stretch=ss,jets=sum(len(z['jets'])for z in ss),
         jet_entries=sum(h['jet_matrix']**2 for z in ss for h in z['jets']))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items()if k not in ('direct_sum','stretch')}))
