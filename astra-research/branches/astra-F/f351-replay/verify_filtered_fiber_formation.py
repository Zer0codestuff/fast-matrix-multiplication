from pathlib import Path
from itertools import product
import sys,json
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *

def pm(a,b):
    out={}
    for (i,j),u in a.items():
        for (k,l),v in b.items():
            z=(i+k,j+l);out[z]=out.get(z,Q(0))+u*v
    return {z:v for z,v in out.items()if v}
def pa(a,b,s=1):
    out=a.copy()
    for z,v in b.items():out[z]=out.get(z,Q(0))+s*v
    return {z:v for z,v in out.items()if v}
def pp(a,k):
    b={(0,0):Q(1)}
    for _ in range(k):b=pm(b,a)
    return b
H=[(i,0)for i in range(6)]+[(0,1),(1,1)]
def f_pair(t):
    return ({(4,0):Q(1),(0,2):Q(1),(2,0):-5*t*t,(0,0):4*t**4},
            {(2,1):Q(1),(0,1):-2*t*t})
def wt(p):return p[0]+2*p[1]
def zset(d):return [(i,k-i)for k in range(d+1)for i in range(k+1)]

def small_coeff(t):
    w=7
    exps=[(i,j)for j in range(w//2+1)for i in range(w-2*j+1)]
    f,g=f_pair(t)
    keys=[(r,i,j)for r,h in enumerate(H)for i,j in zset(w//4)if wt(h)+4*(i+j)<=w]
    assert len(keys)==len(exps)
    cols=[]
    for r,i,j in keys:
        v=pm({H[r]:Q(1)},pm(pp(f,i),pp(g,j)))
        assert all(wt(x)<=w for x in v)
        cols.append([v.get(x,Q(0))for x in exps])
    W=tr(cols);Wi=inv(W);assert mm(W,Wi)==eye(len(W))
    out=[[]for _ in range(2)]
    for i in range(2):
        for h in H:
            target=(h[0]+(i==0),h[1]+(i==1))
            rhs=ei(len(exps),exps.index(target))
            rs=mv(Wi,rhs)
            assert mv(W,rs)==rhs
            out[i].append(dict(zip(keys,rs)))
    return out,keys

def coarse(d,t):
    b=zset(d);ix={x:i for i,x in enumerate(b)}
    ls=[];ns=[]
    for j in range(2):
        nodes=[Q(1+k,10000)for k in range(d+1)]
        ns.append(nodes)
        M=Z(len(b),len(b))
        for i,k in enumerate(b):
            z=(k[0]+(j==0),k[1]+(j==1))
            if z in ix:M[ix[z]][i]=Q(1)
            M[i][i]+=t**4*nodes[k[j]]
        ls.append(M)
    return b,ls,ns

def xbuild(d,t):
    C,keys=small_coeff(t)
    b,(F,G),ns=coarse(d,t);c=len(b);D=len(H)*c
    A=[Z(D,D),Z(D,D)]
    mats={(0,0):eye(c),(1,0):F,(0,1):G}
    for l in range(2):
        for i,h in enumerate(H):
            for (r,k,j),p in C[l][i].items():
                if not p:continue
                B=mats[k,j]
                for zz in range(c):
                    for nn in range(c):A[l][r*c+zz][i*c+nn]+=p*B[zz][nn]
    X,Y=A;X2=mm(X,X);Y2=mm(Y,Y)
    assert mm(X,Y)==mm(Y,X)
    DD1=blockdiag([F]*len(H));DD2=blockdiag([G]*len(H))
    assert add(add(add(mm(X2,X2),Y2),scale(X2,-5*t*t)),scale(eye(D),4*t**4))==DD1
    assert add(mm(X2,Y),scale(Y,-2*t*t))==DD2
    return A,ns

def root_certificate(c1,c2):
    # For c2 != 0 use u=x^2 and y=c2/(u-2).
    # Opposite signs on 4 disjoint positive intervals certify exactly 4
    # positive simple quartic roots, each giving two real simple points.
    def p(u):return ((u-1)*(u-4)-c1)*(u-2)**2+c2*c2
    uu=[Q(0),Q(3,2),Q(2),Q(5,2),Q(5)]
    vv=[p(u)for u in uu]
    assert all(vv[j]*vv[j+1]<0 for j in range(len(vv)-1))
    assert c2
    return 8

def verify_survival(d):
    F,_=f_pair(Q(0))
    left={(4*d+5,0):Q(1)}
    right=pm({(5,0):Q(1)},pp(F,d))
    df=pa(left,right,-1)
    assert all(i>=2 and j>=1 for (i,j) in df)
    return len(df)

vals=[]
for d in (1,2):
    base,_=xbuild(d,Q(0));M=len(base[0])
    for t in (Q(1,8),Q(1,32)):
        act,ns=xbuild(d,t)
        e=sum(norm2(add(a,b,-1))for a,b in zip(act,base))
        assert e>0 and e/t**4<(M+1)**7
        rc=sum(root_certificate(s,u)for s,u in product(*ns))
        vals.append(dict(d=d,dimension=M,scale=str(t),rectangular_entries=2*M*M,
                         all_real_roots=rc,weighted_bias2=float(e/t**4)))
ans=dict(status='PASS',fixtures=vals,exact_entries=sum(x['rectangular_entries']for x in vals),
         certified_real_grid_points=sum(x['all_real_roots']for x in vals),
         survival_reductions=[verify_survival(d)for d in (1,2,3,4)])
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items()if k!='fixtures'}))
