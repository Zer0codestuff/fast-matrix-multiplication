from pathlib import Path
from itertools import product
import sys,json,random
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *

def mtarget(B):
    q=len(B);D=q+2
    mats=[eye(D)]
    for j in range(q):
        M=Z(D,D);M[j+1][0]=Q(1)
        for k in range(q):M[-1][k+1]=B[j][k]
        mats.append(M)
    Z0=Z(D,D);Z0[-1][0]=Q(1)
    return mats+[Z0]

def diagonal_replay(pts,B,t,gfun,spec):
    q=len(B);D=len(pts)
    assert D==q+2
    W=[[Q(1)]+[t*x for x in p]+[t*t*gfun(p)]for p in pts]
    Wi=inv(W);assert mm(W,Wi)==eye(D)
    P0=[t*t*gfun(p)for p in pts]
    left=[[Q(1)for p in pts]]+[[t*p[j]for p in pts]for j in range(q)]+[P0]
    A=[mm(mm(Wi,diag(z)),W)for z in left];T=mtarget(B)
    assert A[0]==T[0] and all(x[0][0]==Q(0) for x in T[1:])
    for j in range(1,len(A)):assert [row[0]for row in A[j]]==[row[0]for row in T[j]]
    eps=norm2([r for A1,T1 in zip(A,T)for r in add(A1,T1,-1)])
    amp=max(sq([r[j]for r in Wi])*sq(W[j])*sum(a[j]**2 for a in left)for j in range(D))
    if spec=='split':
        assert eps/t**4<(D+1)**6
    else:
        assert eps/t**2<(D+1)**8
    assert amp*t**4<(D+1)**9
    return dict(q=q,scale=str(t),mode=spec,entries=len(A)*D*D,eps2_scaled=float(eps/(t**(4 if spec=='split'else 2))),amp2_scaled=float(amp*t**4))

def canonical_rational_cw(q,t):
    eta=Q(3,4*q)
    pts=[zeros(q)]+eye(q)+[[eta]*q]
    RT=add(eye(q),[[Q(1,2*q)]*q for _ in range(q)],-1)
    iR=inv(RT)
    pts=[mv(iR,p)for p in pts]
    ws=[q*eta-1]+[-eta]*q+[Q(1)]
    assert sum(ws)==0 and all(sum(p[j]*a for p,a in zip(pts,ws))==0 for j in range(q))
    norm=[[sum(a*p[j]*p[k]for p,a in zip(pts,ws))for k in range(q)]for j in range(q)]
    assert norm==scale(eye(q),-eta)
    assert sum(a*p[0]**2 for p,a in zip(pts,ws))==-eta
    return diagonal_replay(pts,eye(q),t,lambda x:x[0]*x[0],'literal-big-CW')

def mixed(q,t):
    a=[Q((-1)**i,4*q)for i in range(q)]
    pts=[zeros(q)]+eye(q)+[a]
    ws=[sum(a)-1]+[-x for x in a]+[Q(1)]
    mom=[[sum(w*p[j]*p[k]for p,w in zip(pts,ws))for k in range(q)]for j in range(q)]
    assert rk(mom)==q
    B=scale(mom,1/mom[0][0])
    return diagonal_replay(pts,B,t,lambda x:x[0]*x[0],'mixed-signatures')

def split(t):
    pts=[list(map(Q,p))for p in product((-1,1),repeat=2)]
    return diagonal_replay(pts,[[Q(0),Q(1)],[Q(1),Q(0)]],t,lambda x:x[0]*x[1],'split')

def differences():
    rr=random.Random(137);cases=0
    for q in range(2,8):
        for _ in range(30):
            x=[Q(rr.randint(-6,6),17)for i in range(q)]
            y=[Q(rr.randint(-6,6),17)for i in range(q)]
            a=[u-v for u,v in zip(x,y)];b=[u+v for u,v in zip(x,y)]
            D=[[x[i]*x[j]-y[i]*y[j]for j in range(q)]for i in range(q)]
            assert D==[[(a[i]*b[j]+a[j]*b[i])/2 for j in range(q)]for i in range(q)]
            assert norm2(D)>=sq(a)*sq(b)/2 and rk(D)<=2
            if q==2:assert D[0][0]*D[1][1]-D[0][1]**2==-(x[0]*y[1]-x[1]*y[0])**2
            cases+=1
    return cases
res=[canonical_rational_cw(q,t)for q in range(2,9)for t in (Q(1,8),Q(1,64))]
res +=[mixed(q,t)for q in (2,3,5)for t in (Q(1,8),Q(1,64))]+[split(t)for t in (Q(1,8),Q(1,64))]
ans=dict(status='PASS',cases=res,exact_slice_coefficients=sum(x['entries']for x in res),pair_differences=differences())
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items()if k!='cases'}))
