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
if args.indices=='all':indices=[0]
else:indices=[int(i)for i in args.indices.split(',')]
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
def solve_panel(idx):
    J0=json.load(open('FMM-A1190-double-double-joint-kernel-rigidity.json'))
    L0=json.load(open('FMM-A1173-complete-rational-segre-family-arrangement.json'))
    def bc(M):return M[:,list(M.rref()[1])]
    def dy(u,v):return (sp.Matrix(u)*sp.Matrix(v).T).reshape(165,1)
    def cc(M):return sp.Matrix.hstack(*M)
    i,j=(9,10)
    c=rq(A['triples'][0][-1]);D9=rq(A['pairs'][0][-1])
    d0=next(D9[t,:]for t in range(D9.rows)if rk(D9[t,:].col_join(c))==2)
    U=c.col_join(d0)
    L11=W[11].T.gauss_jordan_solve(c.T)[0].T * Q[11]
    assert L11*S==c
    A2=J0['large_component']
    I=list(E.T.rref()[1]);Ei=E[I,:].inv()
    Basis=[cc([dy(u,v)if k==0 else dy(v,u)for v in V])for k,u,V in L0['families']]
    Basis += [dy(u,v)for u,v in L0['isolated']]
    Basis=[Ei*M[I,:]for M in Basis]
    C=bc(cc([Basis[j]for j in range(len(Basis))if j not in A2]))
    K=rq(J0['target_kernel'])
    B=Basis[2]
    h=L11*B;j=next(j for j,t in enumerate(h)if t)
    b0=B[:,j]/h[j]
    b1=B*ker(h)
    assert b1.cols==1
    V=[]
    for j in range(2):
        u,free=U.gauss_jordan_solve(sp.eye(2)[:,j]);u=u.subs({r:0 for r in free})
        V.append(S*u-(b0 if j==0 else sp.zeros(E.cols,1)))
    D0=cc([C,K,*V,b1])
    DD=[prim(D0[:,i]) for i in range(D0.cols)]
    D=cc([q[0]for q in DD])
    assert D.rank()==D.cols
    L=sp.eye(D.rows)
    V=sp.eye(D.rows)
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
    vals=sorted(set(tuple(v)for v,_ in cert))
    X=sp.symbols('s t u')
    terms=[sp.prod(X[i-(n-3)]for i in jj)for jj in pure]
    expr=[str(sp.factor(sum(z*t for z,t in zip(f,terms)))) for f in vals]
    amp=[str(z[1])for z in DD[-3:]]
    print(idx,'rows',len(data),'pure',expr,'amp',amp,flush=True)
    return dict(case=idx,constraint=w(L),projection=w(V),gauge=w(D),
                active_projection=amp,cert=cert,expr=expr)
out=[]
for k in indices:
    if time.monotonic()>deadline:break
    out.append(solve_panel(k))
with Path(f'FMM-A1191-double-double-rigid-pencil-cubics-{args.tag}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('completed',len(out),flush=True)
