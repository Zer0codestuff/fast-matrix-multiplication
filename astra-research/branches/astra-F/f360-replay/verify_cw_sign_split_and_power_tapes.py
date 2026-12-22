from pathlib import Path
from itertools import product
import sys,json,ast,random
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *
A=ast.parse((branch/'f358-replay/verify_big_cw_circuit_and_split_exception.py').read_text())
A.body=[f for f in A.body if isinstance(f,ast.FunctionDef)and
        f.name in ['mtarget','diagonal_replay','canonical_rational_cw']]
exec(compile(A,'f358-primary-fixture','exec'),globals())

def sub(a,b):return [x-y for x,y in zip(a,b)]
def plus(a,b):return [x+y for x,y in zip(a,b)]
def sign_tree(h,nextra):
    D=2**(h-1)+nextra
    e=Q(1,8)**(2**h)
    rs=[Q(1,8)**(2**h-2**(h-1-l))for l in range(h)]
    rng=random.Random(243+h+nextra)
    profiles=[]
    for z in product((-1,1),repeat=h):
        for repeat in range(1):
            v=[];base=0
            for l in range(h):
                a=[Q(rng.randrange(-2,3))*e/32 if repeat else Q(0)for i in range(D)]
                a[base]+=z[l]*rs[l];v.append(a)
                base=2*base+(z[l]>0)
            profiles.append(v)
    tests=0
    for i,p in enumerate(profiles):
        for j,q in enumerate(profiles[:i]):
            dd=[sq(sub(a,b))for a,b in zip(p,q)];g0=sum(dd)
            for l in range(h):
                assert dd[l]*sq(plus(p[l],q[l])) <= (20*h*D)*e*e*g0
                tests+=1
    anchors=[[]for _ in range(h)];nodes=0
    def rec(S,remain):
        nonlocal nodes
        nodes+=1
        if not remain:return
        g0=max(remain,key=lambda l:max(sq(profiles[i][l])for i in S))
        i0=max(S,key=lambda i:sq(profiles[i][g0]))
        r0=profiles[i0][g0]
        if sq(r0)<(h*D*e)**2:
            for j in S:
                for l in remain:assert sq(profiles[j][l])<(h*D*e)**2
            return
        anchors[g0].append(r0)
        ss=[[],[]]
        for j in S:
            v=profiles[j][g0];pp=sq(sub(v,r0));nn=sq(plus(v,r0))
            assert min(pp,nn)<(h*D*e)**2
            ss[pp>nn].append(j)
        for t in ss:
            if t:rec(t,[z for z in remain if z!=g0])
    rec(list(range(len(profiles))),list(range(h)))
    for l,a in enumerate(anchors):
        assert len(a)<=2**(h-1)
        if a:
            v=solve(a)[1][0]
        else:
            v=ei(D,0)
        assert v and sq(v)>0
        for p in profiles:
            assert sum(x*y for x,y in zip(v,p[l]))**2<=(h*D*e)**2*sq(v)
    return dict(h=h,q=D,nodes=len(profiles),tested_pairs=tests,tree_nodes=nodes,anchors=[len(x)for x in anchors])

def base_tape(q,t):
    eta=Q(3,4*q)
    pts=[zeros(q)]+eye(q)+[[eta]*q]
    RT=add(eye(q),[[Q(1,2*q)]*q for _ in range(q)],-1)
    iR=inv(RT)
    pts=[mv(iR,p)for p in pts]
    W=[[Q(1)]+[t*x for x in p]+[t*t*p[0]**2]for p in pts]
    Wi=inv(W)
    profile=tr(W)
    T=mtarget(eye(q))
    A=[mm(mm(Wi,diag(z)),W)for z in profile]
    norm=lambda TT:sum(norm2(j)for j in TT)
    cross=sum(x*y for U,V in zip(A,T)for a,b in zip(U,V)for x,y in zip(a,b))
    amp2=max(sq([r[j]for r in Wi])*sq(W[j])*sum(a[j]**2 for a in profile)for j in range(len(pts)))
    return A,T,norm(A),norm(T),cross,amp2,W,Wi,profile

def power(q,h,t):
    A,T,nA,nT,corr,g,_,_,_=base_tape(q,t);D=q+2;n=D**h
    X=nA**h+nT**h-2*corr**h
    assert X>0 and X/t**2<(n+1)**12
    assert (g*t**4)**h<(n+1)**12
    assert A[0]==eye(D)
    # Verify a full tensor-product slice simultaneously; indexed factors
    # permit exact reconstruction of its coefficients using the product sum.
    mats=[1+(j%q)for j in range(h)]
    AA=eye(1)
    for k in mats:
        old=len(AA);Z=Z0=Zmat(old*D)
        for i,j,r,c in product(range(old),range(old),range(D),range(D)):
            Z[i*D+r][j*D+c]=AA[i][j]*A[k][r][c]
        AA=Z
    checks=0
    for u,v in product(product(range(D),repeat=h),repeat=2):
        j=0;k=0;z=Q(1)
        for l in range(h):j=j*D+u[l];k=k*D+v[l];z*=A[mats[l]][u[l]][v[l]]
        assert AA[j][k]==z;checks+=1
    return dict(q=q,h=h,count=n,coefficients=checks,error2_scale=float(X/t**2),amp2_scale=float((g*t**4)**h))

def Zmat(n):return [zeros(n)for _ in range(n)]
trials=[sign_tree(h,2)for h in (1,2,3,4,5)]
pw=[power(q,h,t)for q,h in ((2,2),(3,2),(2,3),(5,2),(3,3))for t in (Q(1,8),Q(1,64))]
ans=dict(status='PASS',tree=trials,powers=pw,profile_pairs=sum(x['tested_pairs']for x in trials),
         exact_power_slice_entries=sum(x['coefficients']for x in pw))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items()if k not in ('tree','powers')}))
