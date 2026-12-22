from pathlib import Path
from itertools import product
from math import lcm,comb
import ast,json,sys
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *
a=ast.parse((branch/'f349-replay/verify_simplex_grid_and_syzygies.py').read_text())
a.body=[x for x in a.body if isinstance(x,ast.FunctionDef)and
        x.name in {'degset','diag_move','mul_linear','p_add','p_val','p_diff'}]
exec(compile(a,'f349-replay-core','exec'),globals())

def poly1(a,b):
    ans=zeros(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): ans[i+j]+=x*y
    return ans
def rem(a,f):
    p=a.copy();d=len(f)-1
    for j in range(len(p)-1,d-1,-1):
        for i in range(d):p[j-d+i]-=p[j]*f[i]
        p[j]=Q(0)
    return (p[:d]+zeros(d))[:d]

def normalized_cells(z,d,field):
    if field=='C':
        return [[Q(-(k+1))]+zeros(z-1)+[Q(1)]for k in range(d+1)]
    if z==1:return [[Q(-(k+1)),Q(1)]for k in range(d+1)]
    seed=list(range(1,z))+[-z*(z-1)//2]
    allsets=[[Q(c*((z+1)**k))for c in seed]for k in range(d+1)]
    assert len(set(sum(allsets,[])))==z*(d+1)
    got=[]
    for rr in allsets:
        assert not sum(rr)
        f=[Q(1)]
        for x in rr:f=poly1(f,[-x,Q(1)])
        got.append(f)
    return got

def fixture(a,d,field,eta):
    q=len(a);coarse=degset(q,d);res=list(product(*(range(k)for k in a)))
    idxlist=list(product(coarse,res));n=len(idxlist);ix={x:i for i,x in enumerate(idxlist)}
    assert n==len(res)*comb(d+q,q)
    w=[Q(1,k) if field=='C' else max(Q(1,k),Q(1,2))for k in a]
    e0=lcm(*(x.denominator for x in w));u=[int(x*e0)for x in w]
    normal=[normalized_cells(k,d,field)for k in a]
    rems={}
    for j in range(q):
        for b in range(d+1):
            f=[Q(1)]
            for p in range(b):f=poly1(f,normal[j][p])
            for rr in range(a[j]):
                for c in range(d+1):
                    rems[j,b,rr,c]=rem(zeros(rr)+f,normal[j][c])
    W0=Z(n,n)
    for i,(alpha,ti) in enumerate(idxlist):
        for j,(beta,ri) in enumerate(idxlist):
            z=Q(1)
            for k in range(q):z*=rems[k,beta[k],ri[k],alpha[k]][ti[k]]
            W0[i][j]=z
    Wi0=inv(W0)
    g=[sum((az*r+s)*uj for az,r,s,uj in zip(a,beta,ri,u)) for beta,ri in idxlist]
    W=mm(W0,diag([eta**k for k in g]));Wi=mm(diag([eta**(-k)for k in g]),Wi0)
    assert mm(W,Wi)==eye(n)
    gamma=d*max(Q(k)*x for k,x in zip(a,w))+sum((k-1)*x for k,x in zip(a,w))
    assert max(g)==int(gamma*e0)
    t=eta**e0
    check=0
    err=Q(0)
    for j in range(q):
        L=Z(n,n);T=Z(n,n);E=Z(n,n)
        for k,(b,r) in enumerate(idxlist):
            if r[j]+1<a[j]:
                l=ix[b,diag_move(r,j,1)]
                L[l][k]=eta**u[j]
                T[l][k]=Q(1)
            else:
                for h,c in enumerate(normal[j][b[j]][:-1]):
                    l=ix[b,diag_move(r,j,h-r[j])]
                    L[l][k]=-c*eta**u[j]
                    E[l][k]=-c*eta**((a[j]-h)*u[j])
                b1=diag_move(b,j,1)
                if b1 in coarse:
                    T[ix[b1,diag_move(r,j,-r[j])]][k]=Q(1)
        X=mm(mm(Wi,L),W)
        assert X==add(T,E)
        assert all(abs(z)<=max(abs(x)for p in normal[j] for x in p)*t for row in E for z in row)
        err+=norm2(E)
        check+=n*n
    amp_scale=norm2(W)*norm2(Wi)*eta**(2*max(g))
    assert amp_scale>0
    return dict(a=a,d=d,field=field,eta=str(eta),count=n,exact_entries=check+n*n,
                gamma=str(gamma),scaled_err2=float(err/(t*t)),scaled_evaluation_cond2=float(amp_scale))

def check_module(q,d,t,local_nodes):
    n=len(local_nodes)
    boundary=[x for x in degset(q,d+1)if sum(x)==d+1]
    subsets=[[tuple(coords[j][alpha[j]]for j in range(q))for alpha in degset(q,d)]for coords in local_nodes]
    # Three P generators mixed by a constant invertible change of residue basis.
    H=[[Q(1),Q(1),Q(0)],[Q(0),Q(1),Q(1)],[Q(1),Q(0),Q(2)]]
    assert n==3
    Hi=inv(H)
    polys={}
    csts={}
    for a in boundary:
        cur=[]
        for sets in local_nodes:
            G={(0,)*q:Q(1)}
            for j,k in enumerate(a):
                for i in range(k):G=mul_linear(G,j,-sets[j][i])
            cur.append(G)
        for i in range(n):
            for j in range(n):
                poly={}
                for c in range(n):poly=p_add(poly,cur[c],Hi[i][c]*H[c][j])
                polys[a,i,j]=poly
    # Check every column syzygy by leading degree reduction, with arbitrary
    # constant matrices automatically mixed across the free generators.
    syzc=0
    for a in boundary:
        for i,j in product(range(q),repeat=2):
            if not a[i] or i==j:continue
            b=diag_move(diag_move(a,i,-1),j,1)
            for col in range(n):
                p0=[p_add(mul_linear(polys[a,r,col],j,0),mul_linear(polys[b,r,col],i,0),-1)
                    for r in range(n)]
                cs={(gamma,r):p0[r].get(gamma,0)for gamma in boundary for r in range(n)}
                for r in range(n):
                    for (gamma,h),c in cs.items():p0[r]=p_add(p0[r],polys[gamma,r,h],-c)
                    assert not p0[r]
                syzc+=1
    fib=[]
    for node in sorted(set(sum(subsets,[]))):
        h=sum(node in sub for sub in subsets)
        rows=[[p_val(polys[a,i,j],node)for a in boundary for j in range(n)]for i in range(n)]
        assert rk(rows)==n-h
        null=solve(tr(rows))[1]
        assert len(null)==h
        extra=[]
        for u in null:
            for t0 in range(q):
                extra.append([sum(u[i]*p_val(p_diff(polys[a,i,j],t0),node)for i in range(n))
                              for a in boundary for j in range(n)])
        assert rk(rows+extra)==n+(q-1)*h
        fib.append(h)
    assert min(fib)==1 and max(fib)==n
    return dict(q=q,d=d,residue=n,syzygies=syzc,profiles=len(fib),fiber_sizes=fib)

rs=[fixture(a,d,f,t)for a,d in [([3,1],2),([2,3],1),([2,1,2],1),([1,4],2)]
    for f in ('R','C')for t in (Q(1,4),Q(1,10))]
sets=[[[Q(v,8)for v in col]for col in X]for X in [([0,1,2],[0,2,4]),([0,1,3],[0,3,4]),([0,3,4],[0,1,2])]]
ss=[check_module(2,d,Q(1,8),sets)for d in (1,2)]
ans=dict(status='PASS',grids=rs,modules=ss,exact_entries=sum(x['exact_entries']for x in rs),
         module_profiles=sum(x['profiles']for x in ss),module_syzygies=sum(x['syzygies']for x in ss))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items()if k not in ('grids','modules')}))
