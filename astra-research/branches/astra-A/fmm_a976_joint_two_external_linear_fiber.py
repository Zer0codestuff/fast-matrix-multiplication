"""Reconstruct the native matrices and external two-product tensor jointly."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=12)
p.add_argument('--input',default='FMM-A974-two-external-occupancy-axis1-offset0.json')
p.add_argument('--tag',default='A974');opt=p.parse_args()
a=opt;a.offset=0;deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a962_joint_same_axis_group_contacts.py').read_text();exec(s[s.index("s=Path('fmm_a951"):s.index('E=json.load')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
H=json.load(open(opt.input));B0=json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))
H0={tuple(z['helpers']):z['unknown']for z in H}
def basis(A):
    return sp.Matrix.hstack(*A.columnspace())if any(A)else sp.zeros(A.rows,0)
def try_fiber(E,m):
    ax=E['axis'];u,v=[k for k in range(3)if k!=ax];J=I+E['helpers'];T=compact(J)
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    dims=[len(t)for t in T[0]];d=dims[ax];r=dims[u];s=dims[v]
    Z=[sp.zeros(r,s)for j in L]
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*sp.Matrix(t[u])*sp.Matrix(t[v]).T
    D=E['cuts'];active=[j for j in range(n)if m[j]]
    C={i:[sp.eye(r),sp.eye(s)]for i in [*active,n]}
    tight=[]
    for i,z in enumerate(D):
        if sum(m[j]for j in z['J'])+2!=z['rank']:continue
        tight.append(i)
        M=sum((c*Z[j]for c,j in zip(z['y'],z['J'])),sp.zeros(r,s))
        A=[basis(P)for P in (M,M.T)]
        for j in [*[j for j in z['J']if m[j]],n]:
            C[j]=[meet(W,V)for W,V in zip(C[j],A)]
    slots={};X=[]
    def sparse(w):
        return [(i,Q(str(x)))for i,x in enumerate(w)if x]
    for i in [*active,n]:
        U,V=C[i];k=len(X);B1=[sp.Matrix(L[i])]if i<n else [sp.eye(d)[:,j]for j in range(d)]
        U0=[sparse(U[:,j])for j in range(U.cols)]
        V0=[sparse(V[:,j])for j in range(V.cols)]
        for b in B1:
            B2=sparse(b)
            for No in U0:
                for Xi in V0:
                    X.append([((h*r+a)*s+c,str(b0*na*xi))
                              for (h,b0),(a,na),(c,xi)in itertools.product(B2,No,Xi)])
        slots[i]=(k,len(X),[len(B1),U.cols,V.cols])
    W=[sum(L[i][h]*Z[i][a,c]for i in range(n))for h,a,c in itertools.product(range(d),range(r),range(s))]
    k=len(X);A=flint.fmpq_mat(len(W),k+1)
    for j,w in enumerate(X):
        for i,z in w:A[i,j]=flint.fmpq(z)
    for i,x in enumerate(W):
        if x:A[i,k]=flint.fmpq(str(x))
    R0,rank=A.rref()
    K=[next(j for j in range(k+1)if R0[i,j])for i in range(rank)]
    if k in K:return dict(tight=tight,dims={str(i):p[2]for i,p in slots.items()},variables=k,inconsistent=True)
    free=sorted(set(range(k))-set(K));q0=len(free)
    def val(t):
        pos={j:sp.Rational(x)for j,x in zip(free,t)}
        for i,j in enumerate(K):pos[j]=sp.Rational(str(R0[i,k]))-sum(sp.Rational(str(R0[i,d]))*pos[d]for d in free if R0[i,d])
        return [pos[x]for x in range(k)]
    def fact(P,Q0):
        U=C[P][0];V=C[P][1];lo,hi,ds=slots[P]
        return [sp.Matrix(ds[1],ds[2],Q0[lo+i*ds[1]*ds[2]:lo+(i+1)*ds[1]*ds[2]]) for i in range(ds[0])]
    def cp(P,factors,bs):
        U,V=C[P];L0=[]
        for bv,Z0 in zip(bs,factors):
            Z=U*Z0*V.T;B=basis(Z)
            if not B.cols:continue
            R=B.gauss_jordan_solve(Z)[0]
            for i in range(B.cols):
                y=[None]*3;y[ax]=bt(bv);y[u]=bt(B[:,i]);y[v]=bt(R[i,:]);L0.append(prim(y))
        return L0
    def ext(Q0):
        F=fact(n,Q0);N=sp.Matrix([list(w)for w in F])
        B=basis(N)
        if B.cols>2:return None
        if B.cols==0:return []
        G=B.gauss_jordan_solve(N)[0];W=[sp.Matrix(*F[0].shape,list(G[i,:]))for i in range(B.cols)]
        if B.cols==1:return cp(n,W,[B[:,0]])if rk(W[0])<=2 else None
        if W[0].shape!=(2,2):
            # Handle only exact 2x2 passage; leave other profiles unresolved.
            return None
        A,B0=W;t=sp.symbols('t');f=sp.Poly((A+t*B0).det(),t);V0=[]
        if f.is_zero:V0=[(1,0),(0,1)]
        else:
            V0=[(1,z)for z in sp.roots(f)if z.is_Rational]
            if not B0.det():V0.append((0,1))
        if len(V0)!=2:return None
        H0=sp.Matrix(V0).T.inv();T0=B*H0.T
        return cp(n,[a*A+b*B0 for a,b in V0],[T0[:,i]for i in range(2)])
    zero=val([0]*q0);nr=[rk(fact(i,zero)[0])for i in active]
    er=dict(v=basis(sp.Matrix([list(w)for w in fact(n,zero)])).cols,
            uv=[rk(x)for x in fact(n,zero) if any(x)][:6])
    data=dict(tight=tight,dims={str(i):p[2]for i,p in slots.items()},variables=k,
              rank=rank,free=q0,zero_native_ranks=nr,zero_exterior=er)
    if not q0 and any(r>m[i]for i,r in zip(active,nr)):return dict(**data,excluded_by_unique_native_rank=True)
    pool=[[0]*q0]
    if q0<=15:
        pool.extend([[j if i==k else 0 for i in range(q0)]for k in range(q0)for j in (-1,1)])
        pool.extend([[rng.choice([-1,0,1])for i in range(q0)]for _ in range(12)])
    for q in pool:
        if time.monotonic()>deadline:break
        x=val(q);M=[fact(i,x)[0]for i in active]
        if sum(rk(w)for w in M)>16:continue
        E0=ext(x)
        if E0 is None:continue
        U=[w for i,A in zip(active,M)for w in cp(i,[A],[sp.Matrix(L[i])])]
        if len(U)+len(E0)>18:continue
        assert expand(U+E0)==expand(tuple(prim(t)for t in T))
        data['full_witness']=lift(U+E0,J,'A976-fiber-two-external');break
    return data
results=[]
for E in B0:
    if tuple(E['helpers'])not in H0:continue
    for m in H0[tuple(E['helpers'])]:
        if time.monotonic()>deadline or len(results)>=a.limit:break
        r=try_fiber(E,m);print(E['helpers'],m,r,flush=True)
        results.append(dict(helpers=E['helpers'],m=m,**r))
        if r.get('full_witness'):break
    if results and results[-1].get('full_witness'):break
with Path('FMM-A976-two-external-joint-linear-fiber-'+a.tag+'.json').open('x')as file:
    json.dump(results,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(results),'linear-empty',sum(r.get('inconsistent',False)for r in results),'witness',sum(bool(r.get('full_witness'))for r in results),flush=True)
