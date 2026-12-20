"""Exact rational free-factor search in paired dictionaries from new local archives."""
import argparse,collections,itertools,json,math,time
from pathlib import Path
from fractions import Fraction as Q
import flint,z3
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--cell',type=float,default=4.0)
p.add_argument('--axis',type=int,default=1);p.add_argument('--cap',type=int,default=40)
p.add_argument('--packet',type=int,default=-1);opt=p.parse_args()
F=json.load(open('FMM-A945-rational-packet-archive-offset0.json'))
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
t0=time.monotonic();reports=[];win=None
def norm(v):
    v=[Q(x)for x in v];h=math.lcm(*(x.denominator for x in v))
    Y=tuple(int(x*h)for x in v);g=math.gcd(*Y)
    if not g:return Y,Q(0)
    if next(x for x in Y if x)<0:g=-g
    return tuple(x//g for x in Y),Q(g,h)
def expand(T):
    D=collections.Counter()
    for Z in T:
        X=[[(i,x)for i,x in enumerate(v)if x]for v in Z]
        for (i,u),(j,v),(k,w) in itertools.product(*X):D[i,j,k]+=u*v*w
    return {i:x for i,x in D.items()if x}
def fulltest(T,r):
    R=[];K=set(r['slots'])
    W=[tuple(tuple(Q(x)for x in O[k][i])for k in 'uvw')for i in range(313)if i not in K]
    A=[[[Q(x)for x in v]for v in M]for M in r['maps']]
    for t in T:W.append(tuple(tuple(sum(x*y for x,y in zip(row,t[k]))for row in A[k])for k in range(3)))
    truth={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
    assert expand(W)==truth and len(W)<=312
    f=Path(f'FMM-A947-rational-packet-full-779-rank{len(W)}.json')
    with f.open('x')as file:
        json.dump(dict(n=O['n'],m=len(W),**{s:[[str(x)for x in v]for v in M]for s,M in zip('uvw',zip(*W))}),file,separators=(',',':'));file.write('\n')
    return str(f)
def basis(X,p):
    def one(r):
        r={j:x%p for j,x in r.items()if x%p}
        while r:
            k=min(r)
            if k not in R:
                t=pow(r[k],-1,p);R[k]={j:y*t%p for j,y in r.items()};return True
            c=r[k]
            for j,y in R[k].items():
                a=(r.get(j,0)-c*y)%p
                if a:r[j]=a
                else:r.pop(j,None)
        return False
    R={};B=[]
    for j,r in enumerate(X):
        if one(r):B.append(j)
    return B,list(R)
def exact(X):
    for p in (101,103,127):
        B,L=basis(X,p)
        M=flint.fmpq_mat([[X[j].get(i,0)for j in B]for i in L]).inv()
        I={j:k for k,j in enumerate(B)};A=[]
        for j,r in enumerate(X):
            if j in I:A.append({I[j]:Q(1)});continue
            R=M*flint.fmpq_mat([[r.get(i,0)]for i in L])
            W={i:Q(str(R[i,0]))for i in range(len(B))if R[i,0]}
            Q0=collections.Counter()
            for i,t in W.items():
                for j0,y in X[B[i]].items():Q0[j0]+=t*y
            if {i:t for i,t in Q0.items()if t}!=r:break
            A.append(W)
        if len(A)==len(X):return B,A
    raise RuntimeError('modular columns do not span rational dictionary')
ax=opt.axis;u,v=[k for k in range(3)if k!=ax]
for p0,R in enumerate(F):
    if opt.packet>=0 and opt.packet!=p0:continue
    if time.monotonic()-t0>=opt.seconds:break
    T=[]
    for P in R['verified'][:opt.cap]:
        V=[]
        for t in P:
            A=[tuple(map(Q,r))for r in t[:3]];A[2]=tuple(Q(t[3])*x for x in A[2]);V.append(tuple(A))
        T.append(V)
    base=T[0];goal=expand(base)
    assert all(expand(w)==goal for w in T[:5])
    def pair(t):return norm(t[u])[0],norm(t[v])[0]
    native=list(dict.fromkeys(pair(t)for t in base));D=list(dict.fromkeys(native+[pair(t)for z in T for t in z]))
    ks=set(D)
    for k in (0,1):
        H=collections.defaultdict(list)
        for t in D:H[t[k]].append(t[1-k])
        for x,V in H.items():
            for a,b in itertools.combinations(V[:16],2):
                w=norm(tuple(x+y for x,y in zip(a,b)))[0]
                z=(x,w)if k==0 else (w,x)
                if z not in ks:ks.add(z);D.append(z)
    maps={k:i for i,k in enumerate(D)};dv=len(D[0][1]);da=len(base[0][ax])
    X=[{i*dv+j:r*c for i,r in enumerate(z)if r for j,c in enumerate(w)if c}for z,w in D]
    B,Y=exact(X);nb=len(B);P=[[Q(0)]*da for i in range(nb)]
    for t in base:
        j=maps[pair(t)];_,a0=norm(t[u]);_,b0=norm(t[v])
        for l,c in Y[j].items():
            for i,r in enumerate(t[ax]):P[l][i]+=a0*b0*c*r
    I=set(B);K=[i for i in range(len(D))if i not in I]
    S=z3.SolverFor('QF_LRA');S.set(timeout=max(100,int(1000*min(opt.cell,t0+opt.seconds-time.monotonic()))))
    A=[z3.Bool('s'+str(j))for j in range(len(D))]
    V={j:[z3.Real(f'z{j}_{i}')for i in range(da)]for j in K}
    for j in K:S.add(z3.Implies(z3.Not(A[j]),z3.And(*[z==0 for z in V[j]])))
    def q(t):return z3.Q(t.numerator,t.denominator)
    M=collections.defaultdict(list)
    for j in K:
        for i,c in Y[j].items():M[i].append((j,q(c)))
    for i,b in enumerate(B):
        assert Y[b]=={i:Q(1)}
        V[b]=[q(r)-z3.Sum(*[c*V[j][t]for j,c in M[i]])for t,r in enumerate(P[i])]
        S.add(z3.Implies(z3.Not(A[b]),z3.And(*[z==0 for z in V[b]])))
    S.add(z3.PbLe([(s,1)for s in A],18));z=S.check()
    reports.append(dict(packet=p0,helpers=R['helpers'],states=len(T),atoms=len(D),basis=nb,answer=str(z)))
    print(p0,R['helpers'],'states',len(T),'pair atoms',len(D),'Q rank',nb,'result',z,flush=True)
    if z==z3.sat:
        m=S.model();T0=[]
        def cv(x):return Q(x.numerator_as_long(),x.denominator_as_long())
        for j,(r,c) in enumerate(D):
            y=tuple(cv(m.eval(x,model_completion=True))for x in V[j])
            if any(y):
                t=[None]*3;t[u]=r;t[v]=c;t[ax]=y;T0.append(tuple(t))
        assert expand(T0)==goal and len(T0)<=18
        win=fulltest(T0,R);print('VERIFIED',win,flush=True);break
with Path(f'FMM-A947-rational-packet-dictionary-support-axis{ax}-packet{opt.packet}.json').open('x')as file:
    json.dump(dict(reports=reports,witness=win),file,indent=2);file.write('\n')
