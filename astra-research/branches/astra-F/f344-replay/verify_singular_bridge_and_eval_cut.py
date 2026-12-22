from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *

def L(k):
    X,Y=Z(k,k+1),Z(k,k+1)
    for i in range(k):
        X[i][i]=Q(1);Y[i][i+1]=Q(1)
    return X,Y

def single(k,side):
    nodes=[Q(j)for j in range(1,k+2)]
    V=[[z**i for i in range(k+1)]for z in nodes]
    W=inv(V);ans=[]
    for j,z in enumerate(nodes):
        out=[row[j]for row in W];inp=[z**i for i in range(k)]
        if side=='R':out,inp=inp,out
        ans.append((Q(1),z,out,inp))
    A,B=L(k)
    if side=='L':A=tr(A);B=tr(B)
    return A,B,ans,[(0,k)] if side=='R' else []

def canon_pair(k,l):
    D=k+l+1
    A0,B0=Z(D,D),Z(D,D)
    for j in range(k):
        A0[j][j]=Q(1);B0[j][j+1]=Q(1)
    for i in range(l):
        A0[k+i][k+1+i]=Q(1);B0[k+i+1][k+1+i]=Q(1)
    return A0,B0

def pair(k,l,t):
    D=k+l+1
    A0,B0=canon_pair(k,l)
    A=[row.copy()for row in A0];B=[row.copy()for row in B0]
    poly=[Q(1)];roots=[Q(j)for j in range(1,D+1)]
    for lam in roots:
        new=zeros(len(poly)+1)
        for j,c in enumerate(poly):new[j]+=lam*c;new[j+1]+=c
        poly=new
    for d,c in enumerate(poly):
        h=min(d,D-1);j=min(k,h);i=h-j
        assert j<=k and i<=l
        (A if d==D else B)[k+i][j]+=(-1)**(l+D-1-h)*c
    assert det(A)==1
    for z in range(-D-1,D+2):
        test=det(add(scale(A,Q(z)),B));p=Q(1)
        for a in roots:p*=z+a
        assert test==p
    K=mm(B,inv(A));Ws=[]
    for lam in roots:
        space=solve(add(K,scale(eye(D),lam),-1))[1]
        assert len(space)==1;Ws.append(space[0])
    W=tr(Ws);WiA=mm(inv(W),A)
    assert mm(W,WiA)==A and mm(mm(W,diag(roots)),WiA)==B
    ans=[]
    for j,z in enumerate(roots):
        out=[W[i][j]*(Q(1)if i<k else t)for i in range(D)]
        inp=[WiA[j][i]*(Q(1)if i<=k else 1/t)for i in range(D)]
        ans.append((Q(1),z,out,inp))
    return A0,B0,ans,[(0,k)]

def actual(rlist,llist,saved,t):
    pieces=[pair(k,l,t)for k,l in zip(rlist[:saved],llist[:saved])]
    pieces +=[single(k,'R')for k in rlist[saved:]]+[single(l,'L')for l in llist[saved:]]
    m=sum(len(A)for A,B,C,d in pieces)
    n=sum(len(A[0])for A,B,C,d in pieces)
    A0=Z(m,n);B0=Z(m,n)
    mo=no=0;tape=[];take=[]
    for A,B,T,V in pieces:
        a=len(A);b=len(A[0])
        for i in range(a):
            A0[mo+i][no:no+b]=A[i];B0[mo+i][no:no+b]=B[i]
        tape.extend((x,y,zeros(mo)+out+zeros(m-mo-a),zeros(no)+inp+zeros(n-no-b))for x,y,out,inp in T)
        take.extend((no+i,k)for i,k in V)
        mo+=a;no+=b
    return A0,B0,tape,take

def fixture(rlist,llist,saved,t):
    A0,B0,tape,blocks=actual(rlist,llist,saved,t)
    m=len(A0);n=len(A0[0]);r=len(tape);N=2*n
    A=Z(m,n);B=Z(m,n);amp=Q(0)
    for x,y,out,inp in tape:
        amp=max(amp,(x*x+y*y)*sq(out)*sq(inp))
        for i in range(m):
            for j in range(n):
                A[i][j]+=x*out[i]*inp[j]
                B[i][j]+=y*out[i]*inp[j]
    err=norm2(add(A,A0,-1))+norm2(add(B,B0,-1))
    assert 0<err<(m+n+1)**6*t*t
    assert amp*t*t<(m+n+1)**12
    F=[a+b for a,b in zip(A,B)]
    Fit=mm(inv(mm(F,tr(F))),F)
    z=[Q(j)for j in range(r+1)]
    xi=next(z0 for z0 in z if all(y-z0*x for x,y,_,_ in tape))
    C=Z(len(blocks),N)
    for j,(i,k) in enumerate(blocks):
        for h in range(k+1):
            C[j][i+h]=-xi**(h+1);C[j][n+i+h]=xi**h
    assert not any(map(any,mm(C,tr([a+b for a,b in zip(A0,B0)]))))
    evaluations=[]
    for x,y,out,inp in tape:
        atom=[x*a for a in inp]+[y*a for a in inp]
        res=[a-b for a,b in zip(atom,mv(tr(F),mv(Fit,atom)))]
        evaluations.append(mv(C,res))
    assert rk(evaluations)<=r-m<len(blocks)
    c=solve(evaluations)[1][0]
    w=zeros(n)
    for z0,(i,k) in zip(c,blocks):
        w[i:i+k+1]=[z0*xi**h for h in range(k+1)]
    assert sq(mv(A0,w))>=sq(c)>0
    ratios=[]
    for x,y,out,inp in tape:
        rr=sum(a*b for a,b in zip(inp,w))
        ratios.append(rr*rr/(sq(c)*sq(inp)*t*t))
    assert max(ratios)<(m+n+1)**16
    return dict(right=rlist,left=llist,count=r,m=m,n=n,saved=saved,scale=str(t),
                evaluations=len(evaluations)*len(blocks),xi=str(xi),coeffs=2*m*n,
                scaled_error=float(err/(t*t)),scaled_amp=float(amp*t*t))

testcases=[([1],[1]),([2],[1,2]),([1,2,1],[2,1]),([2,3,1],[2,1,1]),([1,1,2],[3,2,1,1])]
rows=[]
for r,l in testcases:
    for s in range(1,min(len(r),len(l))+1):
        for t in (Q(1,8),Q(1,64)):
            rows.append(fixture(r,l,s,t))
ans=dict(status='PASS',cases=rows,coefficient_checks=sum(x['coeffs']for x in rows),
         residual_evaluations=sum(x['evaluations']for x in rows))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items()if k!='cases'}))
