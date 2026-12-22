from pathlib import Path
import ast,sys,json
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *
A=ast.parse((branch/'f358-replay/verify_big_cw_circuit_and_split_exception.py').read_text())
A.body=[f for f in A.body if isinstance(f,ast.FunctionDef)and f.name in ['mtarget']]
exec(compile(A,'f358-primary-fixture','exec'),globals())

def at(q,t,mode):
    D=q+2
    eta=Q(3,4*q)
    pts=[zeros(q)]+eye(q)+[[eta]*q]
    RT=add(eye(q),[[Q(1,2*q)]*q for _ in range(q)],-1)
    iR=inv(RT)
    pts=[mv(iR,p)for p in pts]
    if mode=='gen':
        gs=zeros(D-1)+[-eta]
        fn=lambda x:-mv(RT,x)[0]*mv(RT,x)[1]/eta
    else:
        gs=[Q(0)]+[-4*eta]*(D-1)
        c=-4*eta;u=(c-c*q*eta*eta)/(eta*eta)
        fn=lambda x:c*sq(mv(RT,x))+u*mv(RT,x)[0]*mv(RT,x)[1]
    assert [fn(x)for x in pts]==gs
    W=[[Q(1)]+[t*x for x in p]+[t*t*g]for p,g in zip(pts,gs)]
    Wi=inv(W)
    profiles=tr(W)
    sls=[mm(mm(Wi,diag(z)),W) for z in profiles[:q+1] if mode=='gen']
    if mode!='gen':sls=[mm(mm(Wi,diag(z)),W)for z in profiles]
    assert sls[0]==eye(D)
    for j,M in enumerate(sls):assert [row[0]for row in M]==ei(D,j)
    amp=max(sq([r[j]for r in Wi])*sq(W[j])*sum(z[j]**2 for z in profiles)for j in range(D))
    assert amp*t**4<(D+1)**7
    return sls,amp*t**4

def eval_check(q,mode):
    T=mtarget(eye(q));T=T[:q+1]if mode=='gen'else T
    A,_=at(q,Q(1),mode);B,_=at(q,Q(2),mode)
    H1=[];H2=[]
    for a,b,n in zip(A,B,T):
        da=add(a,n,-1);db=add(b,n,-1)
        e2=scale(add(db,scale(da,Q(2)),-1),Q(1,2))
        e1=add(da,e2,-1)
        if mode=='gen':assert not any(map(any,e2))
        H1.append(e1);H2.append(e2)
    assert any(any(map(any,e))for e in H1)
    if mode!='gen':assert any(any(map(any,e))for e in H2)
    case=[]
    for t in (Q(1,7),Q(1,32),Q(1,64)):
        C,amp=at(q,t,mode)
        for c,n,g,h in zip(C,T,H1,H2):
            assert c==add(add(n,scale(g,t)),scale(h,t*t))
        case.append(dict(q=q,mode=mode,scale=str(t),entries=len(C)*(q+2)**2,amp2_s4=float(amp)))
    return case

res=sum((eval_check(q,mode) for q in range(2,11) for mode in ('gen','full')),[])
ans=dict(status='PASS',cases=res,exact_polynomial_coefficients=sum(x['entries']for x in res))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps(dict(status='PASS',cases=len(res),ordered_coefficients=ans['exact_polynomial_coefficients'])))
