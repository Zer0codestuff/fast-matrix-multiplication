from pathlib import Path
from itertools import product
from math import lcm,comb
import sys,json,ast
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *
A=ast.parse((branch/'f349-replay/verify_simplex_grid_and_syzygies.py').read_text())
A.body=[f for f in A.body if isinstance(f,ast.FunctionDef)and
        f.name in ('degset','diag_move')]
exec(compile(A,'f349-testhelpers','exec'),globals())
A=ast.parse((branch/'f350-replay/verify_stretched_module_and_grid.py').read_text())
A.body=[f for f in A.body if isinstance(f,ast.FunctionDef)and f.name in ('poly1','normalized_cells')]
exec(compile(A,'f350-testhelpers','exec'),globals())

def Sset(a,d):
    S=[tuple(k*b+c for k,b,c in zip(a,beta,r))for beta,r in product(degset(len(a),d),product(*(range(k)for k in a)))]
    return sorted(S,key=lambda z:(sum(z),z))

def simple_abs(a,d,t):
    q=len(a);S=Sset(a,d);n=len(S);idx={x:i for i,x in enumerate(S)}
    def val(a0,b0):
        c=Q(1)
        for u,v in zip(a0,b0):
            for j in range(v):c*=u-j
        return c
    W0=[[val(x,y)for y in S]for x in S];Wi0=inv(W0)
    e=[sum(x)for x in S];pole=max(e)
    assert pole==d*max(a)+sum(x-1 for x in a)
    W=mm(W0,diag([t**k for k in e]));Wi=mm(diag([t**(-k)for k in e]),Wi0)
    assert mm(W,Wi)==eye(n)
    for j in range(q):
        prof=[t*x[j]for x in S]
        X=Z(n,n)
        for i,k in enumerate(S):
            z=diag_move(k,j,1)
            if z in idx:X[idx[z]][i]=Q(1)
        assert mm(mm(Wi,diag(prof)),W)==add(X,diag(prof))
    # Multiply all outputs by t**pole; each exact denominator disappears.
    Wpoly=mm(diag([t**(pole-k)for k in e]),Wi0)
    assert Wpoly==scale(Wi,t**pole)
    return dict(a=a,d=d,D=n,pole=pole,scale=str(t),coefficients=(q+1)*n*n)

def discrete(a,d,field,k):
    S=Sset(a,d)
    ej=[(k+z-1)//z for z in a]
    if field=='R':ej=[max(r,(k+1)//2)for r in ej]
    b=max(sum(x*y for x,y in zip(ej,z))for z in S)
    assert b==d*max(x*y for x,y in zip(a,ej))+sum((x-1)*y for x,y in zip(a,ej))
    orders=[]
    for z,e in zip(a,ej):
        for f in normalized_cells(z,d,field):
            for i,c in enumerate(f[:-1]):
                if c:
                    v=(z-i)*e
                    assert v>=k
                    orders.append(v)
    return dict(k=k,field=field,scale_exps=ej,pole=b,first_nonzero_error_order=min(orders))

spec=[([2,1],2),([3,1],3),([2,3],2),([2,1,1],2),([4,1],2)]
fs=[simple_abs(a,d,t)for a,d in spec for t in (Q(1,8),Q(1,32))]
ds=[]
for a,d in spec:
   steps=[]
   for field in ('C','R'):
      w=[Q(1,z)if field=='C'else max(Q(1,z),Q(1,2))for z in a]
      gamm=d*max(z*v for z,v in zip(a,w))+sum((z-1)*v for z,v in zip(a,w))
      K=lcm(*a,2)
      for k in list(range(1,10))+[K]:
         out=discrete(a,d,field,k);assert Q(out['pole'],k)>=gamm
         if k==K:assert Q(out['pole'],k)==gamm
         steps.append(out)
   ds.append(dict(a=a,d=d,steps=steps))
ans=dict(status='PASS',ordinary_newton=fs,discrete=ds,
         coefficient_identities=sum(z['coefficients']for z in fs),orders_checked=sum(len(x['steps'])for x in ds))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items()if k not in ('ordinary_newton','discrete')}))
