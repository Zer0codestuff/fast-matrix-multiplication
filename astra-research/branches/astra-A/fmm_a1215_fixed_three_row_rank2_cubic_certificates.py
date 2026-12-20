"""Find exact necessary binary cubics on each finite three-exterior coefficient plane."""
import argparse,collections,functools,itertools,json,math,time
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
p=argparse.ArgumentParser()
p.add_argument('--tag',required=True)
p.add_argument('--seconds',type=int,default=50)
p.add_argument('--indices',type=str,default='all')
args=p.parse_args();deadline=time.monotonic()+args.seconds
if args.indices=='all':indices=list(range(14))
else:indices=[int(i)for i in args.indices.split(',')]
Z=json.load(open('FMM-A1214-four-exterior-fixed-low-deficit-rows.json'))
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
F=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
def rq(X): return sp.Matrix(X).applyfunc(sp.Rational)
def w(X):return [[str(v)for v in t]for t in X.tolist()]
def ker(X):
    V=X.nullspace()
    return sp.Matrix.hstack(*V)if V else sp.zeros(X.cols,0)
def prim(x):
    D=math.lcm(*(int(t.q)for t in x));u=[int(t*D)for t in x]
    g=math.gcd(*u);assert g
    return sp.Matrix([v//g for v in u]),sp.Rational(D,g)
def rk(M):
    if not M.rows or not M.cols:return 0
    return fmpq_mat([[str(v)for v in l]for l in M.tolist()]).rref()[1]
S=rq(A['S'])
Q=list(map(rq,F['quotient_functionals']))
W=[P*S for P in Q]
E=sp.Matrix(G['lattice_basis']).T
d,e=15,11
P=103
Perms=[((-1)**sum(x>y for i,x in enumerate(z)for y in z[i+1:]),z)for z in itertools.permutations(range(3))]
def solve_panel(idx,rec):
    R=rq(rec['plane']);assert R.rows==3
    L=[];V=[]
    for j,T in zip(rec['I'],map(rq,rec['rows'])):
        for t in range(T.rows):
            u=T[t,:].T
            f=W[j].T.gauss_jordan_solve(u)[0].T*Q[j]
            z=R.T.gauss_jordan_solve(u)[0].T
            assert f*S==z*R
            L.append(f);V.append(z)
    L=sp.Matrix.vstack(*L);V=sp.Matrix.vstack(*V)
    C=ker(V.T).T*L
    B=ker(C);LB=L*B
    assert rk(LB)==3
    # Parametrize all allowed matrices, with nonzero invertible map on last two coordinates.
    B0=ker(L);D0=sp.Matrix.hstack(*[prim(B0[:,i])[0]for i in range(B0.cols)])
    x=[]
    for j in range(3):
        u,free=LB.gauss_jordan_solve(V[:,j])
        u=u.subs({r:0 for r in free})
        assert L*B*u==V[:,j];x.append(prim(B*u)[0])
    D=D0.row_join(sp.Matrix.hstack(*x))
    assert D.cols==B.cols
    Z0=E*D;Z0=Z0.T.tolist()
    n=len(Z0);p,q=n-2,n-1
    H=[tuple((h,int(b[j]))for h,b in enumerate(Z0)if b[j])for j in range(d*e)]
    pure=list(itertools.combinations_with_replacement(range(n-3,n),3));c0=len(pure)
    mono=[x for x in itertools.combinations_with_replacement(range(n),3)if x not in pure]+pure
    J={x:i for i,x in enumerate(mono)};cnt=len(mono)
    @functools.lru_cache(maxsize=50000)
    def mul(f,g,h):
        Q={}
        for (u,p0),(v,q0),(w,r) in itertools.product(f,g,h):
            j=J[tuple(sorted((u,v,w)))]
            Q[j]=Q.get(j,0)+p0*q0*r
        return tuple((k,v)for k,v in sorted(Q.items())if v)
    def det(I,K):
        Q={}
        for s,ks in Perms:
            y=tuple(sorted(H[e*i+K[j]]for i,j in zip(I,ks)))
            for j,k in mul(*y):Q[j]=Q.get(j,0)+s*k
        ans=tuple((k,v)for k,v in sorted(Q.items())if v)
        if not ans:return ans
        g=math.gcd(*(v for k,v in ans))
        if ans[0][1]<0:g=-g
        return tuple((k,v//g)for k,v in ans)
    seen={}
    for I in itertools.combinations(range(d),3):
        for K in itertools.combinations(range(e),3):
            y=det(I,K)
            if y and y not in seen:seen[y]=[I,K]
    data=sorted(seen,key=lambda k:(len(k),k))
    Piv={};Deps={};Pure=[]
    for k,row in enumerate(data):
        z={i:x%P for i,x in row if x%P}
        dep=[]
        while z:
            j=min(z)
            if j not in Piv:
                u=pow(z[j],-1,P);Piv[j]={h:t*u%P for h,t in z.items()};Deps[j]=[k,dep]
                if j>=cnt-c0:Pure.append(j)
                break
            c=z[j];dep.append(j)
            for i,v in Piv[j].items():
                t=(z.get(i,0)-c*v)%P
                if t:z[i]=t
                elif i in z:del z[i]
        if len(Pure)>=c0:break
    cert=[]
    for j in Pure:
        used={j};todo=[j]
        while todo:
            u=todo.pop()
            for v in Deps[u][1]:
                if v not in used:used.add(v);todo.append(v)
        ii=[Deps[u][0]for u in sorted(used)]
        m=sorted(set(k for i in ii for k,x in data[i]if k<cnt-c0))
        cols0=[{j:x for j,x in data[i]}for i in ii]
        U=sp.Matrix([[a.get(t,0)for a in cols0]for t in m])if m else sp.zeros(0,len(ii))
        Z1=ker(U)
        for k in range(Z1.cols):
            t=Z1[:,k]
            eq=[sum(t[i]*a.get(j,0)for i,a in enumerate(cols0))for j in range(cnt-c0,cnt)]
            if not any(eq):continue
            val,scale=prim(eq);t*=scale
            assert all(sum(t[i]*a.get(j,0)for i,a in enumerate(cols0))==val[j-(cnt-c0)]for j in range(cnt-c0,cnt))
            w0=[[seen[data[i]],str(x)]for i,x in zip(ii,t)if x]
            cert.append([list(map(int,val)),w0])
    X=sp.symbols('s t u')
    terms=[sp.prod(X[i-(n-3)]for i in jj)for jj in pure]
    vals=sorted(set(tuple(v)for v,_ in cert))
    expr=[str(sp.factor(sum(z*t for z,t in zip(f,terms)))) for f in vals]
    amp=w((L*D)[:,-3:])
    V0=sp.Matrix(vals) if vals else sp.zeros(0,len(pure))
    Q0=ker(V0).T
    target=list(itertools.combinations_with_replacement(range(n-3,n),2))
    E0=[]
    for j in range(n-3,n):
        C0=sp.zeros(len(pure),len(target))
        for i,k in enumerate(target):C0[pure.index(tuple(sorted((*k,j)))),i]=1
        E0.append(Q0*C0)
    Q2=ker(sp.Matrix.vstack(*E0))
    quad=[str(sp.factor(sum(z*sp.prod(X[i-(n-3)]for i in q)for z,q in zip(Q2[:,j],target))))for j in range(Q2.cols)]
    print(idx,rec['I'],'rows',len(data),'pure',expr,'quadratic',quad,flush=True)
    return dict(case=idx,cuts=rec['I'],constraint=w(L),projection=w(V),gauge=w(D),
                active_projection=amp,cert=cert,expr=expr,quadratic=quad)
out=[]
for k in indices:
    if time.monotonic()>deadline:break
    out.append(solve_panel(k,Z['forced'][k]))
with Path(f'FMM-A1215-fixed-three-row-rank2-cubic-certificates-{args.tag}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('completed',len(out),flush=True)
