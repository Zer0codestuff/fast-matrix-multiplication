from pathlib import Path
from itertools import product
from math import comb
import sys,random,json,ast
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *
A=ast.parse((branch/'f349-replay/verify_simplex_grid_and_syzygies.py').read_text())
A.body=[f for f in A.body if isinstance(f,ast.FunctionDef)and
        f.name in ('degset','diag_move','direct_eval')]
exec(compile(A,'f349-exact-core','exec'),globals())

def evmon(a,x):
    z=Q(1)
    for i,j in zip(a,x):z*=j**i
    return z

def ideal_target(q,d):
    S=degset(q,d);n=len(S);ix={x:j for j,x in enumerate(S)}
    X=[]
    for j in range(q):
        A=Z(n,n)
        for k,b in enumerate(S):
            y=diag_move(b,j,1)
            if y in ix:A[ix[y]][k]=Q(1)
        X.append(A)
    return S,X

def exact_rays(q,d):
    S,X=ideal_target(q,d);n=len(S);H=comb(d+q-1,q-1)
    dirs=[tuple([Q(1)]+[Q(2**(j*(d+1)**i))for i in range(q-1)])for j in range(H)]
    top=[x for x in S if sum(x)==d]
    extra=[diag_move(x,0,1)for x in top]
    assert len(top)==H and rk([[evmon(a,x)for a in top]for x in dirs])==H
    assert rk([[evmon(a,x)for a in extra]for x in dirs])==H
    points=[tuple(t*y for y in x)for x in dirs for t in range(1,d+3)]
    def ev(x,B):return [evmon(a,x)for a in B]
    rows=[ev(x,S+extra)for x in points];idx=[]
    # Carry the row permutation of exact echelon elimination to obtain an
    # actual independent subset of the chosen points without rank rescans.
    piv=list(range(len(rows))); U=[row.copy()for row in rows]
    for j in range(n+H):
        i=next(i for i in range(j,len(U))if U[i][j])
        U[i],U[j]=U[j],U[i];piv[i],piv[j]=piv[j],piv[i]
        for k in range(j+1,len(U)):
            f=U[k][j]/U[j][j]
            if f:
                for l in range(j,n+H):U[k][l]-=f*U[j][l]
    idx=piv[:n+H]
    W=[rows[i]for i in idx];R=inv(W)[:n]
    E=[ev(points[i],S)for i in idx];assert mm(R,E)==eye(n)
    for j in range(q):assert mm(mm(R,diag([points[i][j]for i in idx])),E)==X[j]
    assert rk([sumrow for x in X for sumrow in x])==n-H
    vals=[[sum((j+1)*X[j][i][v]for j in range(q))for v in range(n)]for i in range(n)]
    assert rk(vals)==n-H
    C=[sum((x[i]for x in X),[])for i in range(n)]
    assert rk(C)==n-1
    return dict(q=q,d=d,border=n,exact=n+H,coefficients=(q+1)*n*n,
                rank_nonidentity=rk(vals),common_kernel=n-rk([row for x in X for row in x]))

def parity(q,d,t):
    S,X=ideal_target(q,d)
    n=len(S);cnt=[sum(sum(b)%2==k for b in S)for k in (0,1)]
    f=max(cnt);r=2*f;rng=random.Random(541+d*82+q)
    for attempt in range(20):
        w0=[tuple(Q(rng.randrange(-7,8))for j in range(q))for i in range(f)]
        Wp=[[evmon(b,x)for b in S]for x in w0]
        if all(rk([[y for b,y in zip(S,row)if sum(b)%2==k]for row in Wp])==cnt[k]for k in (0,1)):break
    else: raise AssertionError('no parity profiles')
    w=w0+[tuple(-y for y in x)for x in w0]
    W=[[evmon(b,x)for b in S]for x in w]
    gram=mm(tr(W),W)
    R0=mm(inv(gram),tr(W))
    assert mm(R0,W)==eye(n)
    for i,b in enumerate(S):
        s=(-1)**sum(b)
        for j in range(f):assert R0[i][j+f]==s*R0[i][j]
    E=mm(W,diag([t**sum(b)for b in S]))
    R=mm(diag([t**(-sum(b))for b in S]),R0)
    assert mm(R,E)==eye(n)
    err=Q(0)
    for i in range(q):
        A=mm(mm(R,diag([x[i]*t for x in w])),E)
        diff=add(A,X[i],-1)
        err+=norm2(diff)
        for j,b in enumerate(S):
            for k,a in enumerate(S):
                if diff[k][j]:
                    assert sum(b)==d
                    assert sum(a)<=d-1 and sum(a)%2==(d+1)%2
    amp2=max(sq(E[i])*sq([row[i]for row in R])*(1+t*t*sq(w[i]))for i in range(r))
    assert amp2*t**(2*d)<(n+1)**(7*d) and err/t**4<(n+1)**(7*d)
    return dict(q=q,d=d,products=r,even=cnt[0],odd=cnt[1],scale=str(t),
                coefficients=(q+1)*n*n,bias2_scale=float(err/t**4),amp2_scale=float(amp2*t**(2*d)))
exact=[exact_rays(q,d)for q,d in [(1,4),(2,1),(2,3),(2,5),(3,2),(3,3),(4,2)]]
caps=[parity(q,d,t)for q,d in [(2,1),(2,2),(2,4),(2,5),(3,2),(3,3)]for t in (Q(1,8),Q(1,64))]
ans=dict(status='PASS',exact=exact,parity=caps,coefficients=sum(z['coefficients']for z in exact+caps))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps(dict(status='PASS',exact_cases=len(exact),parity_cases=len(caps),coefficients=ans['coefficients'])))
