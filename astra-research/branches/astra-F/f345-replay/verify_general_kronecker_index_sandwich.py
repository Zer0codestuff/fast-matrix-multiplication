from pathlib import Path
import sys,json,random
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *

def rectangular_blocks(X):
    M,N=sum(len(x)for x in X),sum(len(x[0])for x in X)
    A=Z(M,N);m0=n0=0
    for a in X:
        m,n=len(a),len(a[0])
        for i in range(m):A[m0+i][n0:n0+n]=a[i]
        m0+=m;n0+=n
    return A

def L(k,z):return [[(z if j==i else Q(0))+(Q(-1)if j==i+1 else Q(0))for j in range(k+1)]for i in range(k)]
def verify_target(right,left,regs,lam,s,t):
    z=lam+t
    blocks=[L(k,z)for k in right]+[tr(L(l,z))for l in left]+[add(scale(eye(k),z),jordan(k,ev),-1)for ev,k in regs]
    Mset=[len(A)for A in blocks];Nset=[len(A[0])for A in blocks]
    M,N=sum(Mset),sum(Nset)
    A=rectangular_blocks(blocks)
    bL,bR=len(left),len(right)
    rho=M-bL;Acount=M+bR;r=Acount+s
    assert rho==N-bR and M+N-r==rho-s
    ds=sorted([k for ev,k in regs if ev==lam],reverse=True)[s]
    basis=[];start=0;regs_used=0
    for ix,k in enumerate(Nset):
        a=[]
        if ix<bR:
            a=[z**j for j in range(k)]
        elif ix>=bR+bL:
            ev0,kk=regs[ix-bR-bL]
            if ev0==lam and kk>=ds and regs_used<s+1:
                a=[t**j for j in range(k)];regs_used+=1
        if a:basis.append(zeros(start)+a+zeros(N-start-k))
        start+=k
    assert len(basis)==bR+s+1==N-(rho-s)+1
    assert rk(basis)==len(basis)
    for w in basis:
        assert sq(mv(A,w))<=t**(2*ds)*sq(w)
    return dict(m=M,n=N,p=r,normal=rho,dmin=ds,s=s,index=rho-s,test_vectors=len(basis))

def factor_check(m,n,r,seed):
    rr=random.Random(seed)
    U=[[Q(rr.randrange(-7,8),5)for _ in range(r)]for _ in range(m)]
    V=[[Q(rr.randrange(-7,8),5)for _ in range(n)]for _ in range(r)]
    assert rk(U)==m and rk(V)==n
    D=diag([Q(rr.randrange(1,10),7)for _ in range(r)])
    UD=mm(U,D)
    Kb=solve(UD)[1]
    # Require Vx annihilate the whole kernel of UD, as in the actual proof.
    restrict=mm(Kb,V) if Kb else []
    W=solve(restrict)[1] if restrict else eye(n)
    assert len(W)>=m+n-r
    assert all(not any(mv(restrict,x))for x in W)
    assert rk([mv(UD,mv(V,x))for x in W])==len(W)
    return dict(m=m,n=n,r=r,lower_index=m+n-r,good_subspace=len(W),checks=len(W)*m)

T=[]
for s in (0,1,2):
    for t in (Q(1,7),Q(1,20)):
        T.append(verify_target([1,2],[3,1,1],[(0,5),(0,3),(0,2),(4,6)],0,s,t))
        T.append(verify_target([1,2,1],[3],[(2,5),(2,3),(2,2),(4,6)],2,s,t))
P=[factor_check(m,n,r,103+m+n+r)for m,n,r in [(3,2,3),(3,3,4),(3,5,6),(6,3,6),(6,6,9),(7,8,11),(8,7,10)]]
ans=dict(status='PASS',targets=T,factor_cases=P,dimension_tests=len(T)+len(P),
         kronecker_vectors=sum(t['test_vectors']for t in T),factor_checks=sum(t['checks']for t in P))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items()if k not in ('targets','factor_cases')}))
