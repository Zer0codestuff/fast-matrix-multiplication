from fractions import Fraction as Q
from pathlib import Path
from math import lcm
from itertools import product
import sys,json,random
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *

def replay_clouds(label,spec):
    n=sum(k for lam,k,c in spec)
    L=lcm(*(k for lam,k,c in spec))
    res=[]
    for s0 in (Q(1,4),Q(1,12),Q(1,40)):
        eta=s0**L
        N=[];target=[];scl=[];u=[];zs=[];ts=[]
        used={}
        for lam,k,c in spec:
            J=jordan(k,lam);target.append(J)
            t=s0**(L//k)
            A=jordan(k);A[-1][0]=Q(c)
            N.append(add(scale(A,t),scale(eye(k),Q(lam))))
            scl.extend(t**j for j in range(k))
            u.extend([Q(k)]+zeros(k-1))
            j=used.get((lam,k),0)
            for i in range(k):zs.append(Q(lam)+t*(6+j+i));ts.append(t)
            used[(lam,k)]=j+k
        A=blockdiag(N);A0=blockdiag(target)
        assert len(set(zs))==n
        cols=[]
        for z,t in zip(zs,ts):
            T=add(scale(eye(n),z),A,-1)
            assert det(T)
            cols.append([t*x for x in mv(inv(T),u)])
        W=tr(cols);Wi=inv(W)
        C=mm(mm(W,diag(zs)),Wi)
        E=add(C,A,-1)
        assert rk(E)==1
        assert mm(E,W)==[[x*y for y in ts]for x in u]
        v=mv(tr(Wi),ts)
        assert E==[[a*b for b in v]for a in u]
        d=diag(scl);di=diag([1/x for x in scl])
        B=mm(mm(d,W),diag([Q(1)]*n));Bi=mm(Wi,di)
        ident=mm(B,Bi)
        corr=[[a*b for b in mv(di,v)]for a in mv(d,u)]
        got=add(mm(mm(B,diag(zs)),Bi),corr,-1)
        assert ident==eye(n) and got==mm(mm(d,A),di)
        assert max(abs(x)for row in add(got,A0,-1) for x in row)<=max(abs(c)for _,_,c in spec)*eta
        assert norm2(W)*norm2(Wi)<Q(10)**100
        amp0=max(sq([row[j]for row in B])*sq(Bi[j])*(1+zs[j]**2) for j in range(n))
        ampB=sq(mv(d,u))*sq(mv(di,v))
        cap=max(x[1] for x in spec)
        tcap=s0**(L//cap)
        amp_scaled=max(amp0,ampB)*tcap**(2*(cap-1))
        res.append(dict(label=label,n=n,products=n+1,s0=str(s0),max_k=cap,
                        coefficients=2*n*n,scaled_amplitude_2=amp_scaled,
                        norm_W_squared=float(norm2(W)),norm_Wi_squared=float(norm2(Wi))))
    a0=res[0]['scaled_amplitude_2'];a1=res[-1]['scaled_amplitude_2']
    assert Q(1,10**18)<a1/a0<10**18
    for z in res:z['scaled_amplitude_2']=float(z['scaled_amplitude_2'])
    return res

def det_val_fixture(s,a,sizes):
    r=random.Random(9217+sum(sizes));n=sum(sizes);m=len(sizes)
    N=blockdiag([jordan(k)for k in sizes])
    W=[[Q(r.randint(-3,4))for _ in range(n)]for __ in range(n)]
    U=[[Q(r.randint(-3,4))for _ in range(s)]for __ in range(n)]
    V=[[Q(r.randint(-3,4))for _ in range(n)]for __ in range(s)]
    E=mm(U,V)
    options=[tr(N),tr(W),tr(E)];out={};checked=0;good=0
    for pick in product(range(3),repeat=n):
        d=det(tr([options[k][j]for j,k in enumerate(pick)]))
        checked+=1
        if d:
            nE=pick.count(2);nW=pick.count(1)
            assert nE<=s and nE+nW>=m
            exp=nW-a*nE
            assert exp>=m-s-a*s
            out[exp]=out.get(exp,Q(0))+d;good+=1
    assert good>0
    return dict(blocks=sizes,s=s,a=a,checked=checked,active=good,lowest=min(k for k in out if out[k]))

rs=replay_clouds('one-center-three-radii',[(0,4,1),(0,3,1),(0,2,1)])
rs+=replay_clouds('two-centers-and-duplicate-radii',[(0,3,1),(0,3,8),(0,2,1),(40,4,1),(40,2,1)])
rs+=replay_clouds('three-centers-and-overlapping-widths',[(-40,3,1),(-40,2,1),(0,2,4),(40,2,9)])
ds=[det_val_fixture(s,a,sz)for s,a,sz in [(1,1,[3,1,1]),(2,2,[2,2,1,1]),(2,3,[3,1,1,1,1])]]
ans=dict(status='PASS',clouds=rs,determinants=ds,ordered_coefficients=sum(x['coefficients']for x in rs),
         determinant_column_patterns=sum(x['checked']for x in ds))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items()if k not in ('clouds','determinants')}))
