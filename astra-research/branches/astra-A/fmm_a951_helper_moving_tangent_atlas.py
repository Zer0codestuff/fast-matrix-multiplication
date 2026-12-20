"""Find helper-moving exact tangent directions in residual rational 19-term packets."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--offset',type=int,default=0)
p.add_argument('--limit',type=int,default=50);p.add_argument('--mixed',type=int,default=30);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(107771)
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));N=313
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
G=json.load(open('FMM-A930-rational-widthfive-exact-batch.json'))['open']
H={tuple(z['helpers'])for z in json.load(open('FMM-A928-widthfive-rational-batch-horn.json'))['result']['horn_closed']}
H|={tuple(z['helpers'])for z in json.load(open('FMM-A935-widthfive-fast-horn.json'))if z['closed']}
M={tuple(z['helpers'])for f in glob.glob('FMM-A932-widthfive-retraction-replay-offset*.json')for z in json.load(open(f))}
D={tuple(z['helpers'])for z in json.load(open('FMM-A933-primitive-helper-packets-and-direct-sums.json'))['results']if z['combined_closed']}
R=[r['helpers']for r in G if tuple(r['helpers'])not in H|M|D]
R=sorted(R)[a.offset:a.offset+a.limit]
truth={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
def expand(T):
    A=collections.Counter()
    for Z in T:
        X=[[(i,x)for i,x in enumerate(v)if x]for v in Z]
        for (i,u),(j,v),(k,w) in itertools.product(*X):A[i,j,k]+=u*v*w
    return {i:x for i,x in A.items()if x}
def compact(J):
    U=[]
    for k in 'uvw':
        A=flint.fmpq_mat([F[k][j]for j in J]);V,r=A.rref()
        Q=[next(j for j in range(A.ncols())if V[i,j])for i in range(r)]
        U.append([[F[k][i][j]for j in Q]for i in J])
    return list(zip(*U))
def jacob(T,free=None):
    eq=collections.defaultdict(dict);vs=[];cols=[]
    for i,Z in enumerate(T):
        for k in range(3):
            if k==free:continue
            gauged=(k<2 if free is None else k==next(z for z in range(3)if z!=free))
            ban=next(j for j,x in enumerate(Z[k])if x)if gauged else -1
            X=[[(i,x)for i,x in enumerate(v)if x]for v in Z]
            for j in range(len(Z[k])):
                if j==ban:continue
                b=len(vs);vs.append((i,k,j));cols.append([])
                W=X[:];W[k]=[(j,1)]
                for (u,p0),(v,q),(w,r) in itertools.product(*W):
                    m=(u,v,w);eq[m][b]=p0*q*r;cols[b].append(m)
    todo=collections.deque(next(iter(V))for V in eq.values()if len(V)==1);zero=set()
    while todo:
        b=todo.popleft()
        if b in zero:continue
        zero.add(b)
        for j in cols[b]:
            E=eq[j];E.pop(b,None)
            if len(E)==1:todo.append(next(iter(E)))
    blocks=[];seen=set()
    for i in range(len(vs)):
        if i in seen or i in zero:continue
        var=[i];rows=set();seen.add(i)
        for j in var:
            for k in cols[j]:
                if k in rows:continue
                rows.add(k)
                for u in eq[k]:
                    if u not in seen:seen.add(u);var.append(u)
        blocks.append((sorted(var),sorted(rows)))
    return eq,vs,zero,blocks
def directions(T,free=None):
    eq,vs,zero,blocks=jacob(T,free);R=[];helper=0
    for J,rows in blocks:
        if not any(vs[i][0]>=14 for i in J):continue
        X=[]
        for k in rows:
            W=[Q(eq[k].get(i,0))for i in J];d=math.lcm(*(x.denominator for x in W))
            X.append([int(x*d)for x in W])
        if len(J)==flint.nmod_mat([[x%101 for x in r]for r in X],101).rank():continue
        A=flint.fmpq_mat(X);B,r=A.rref()
        P=[next(j for j in range(len(J))if B[i,j])for i in range(r)]
        for t in range(len(J)):
            if t in P:continue
            x={vs[J[t]]:Q(1)}
            for i,j in enumerate(P):
                if B[i,t]:x[vs[J[j]]]=-Q(str(B[i,t]))
            X0=flint.fmpq_mat([[str(x.get(vs[j],0))]for j in J])
            assert not any(A*X0)
            if any(j[0]>=14 for j in x):helper+=1
            R.append(x)
    return R,dict(total=len(vs),zero=len(zero),components=[len(J)for J,k in blocks],moving=helper)
def coeffs(T,d):
    L=[[[Q(0)for x in v]for v in t]for t in T]
    for (i,k,j),x in d.items():L[i][k][j]=x
    X=collections.Counter();Y=collections.Counter()
    for i,t in enumerate(T):
        Z=L[i]
        for L0,k0 in ((X,2),(Y,3)):
            for J in itertools.combinations(range(3),k0):
                V=[[(i,x)for i,x in enumerate(v)if x]for v in [Z[k]if k in J else t[k]for k in range(3)]]
                for (i,u),(j,v),(k,w) in itertools.product(*V):L0[i,j,k]+=u*v*w
    return not any(X.values()),not any(Y.values())
def lift_seed(J,T,d,s):
    M=[]
    for k in 'uvw':
        A=sp.Matrix([F[k][i]for i in J]).T;B=sp.Matrix.hstack(*A.columnspace());J0=list(B.T.rref()[1])
        M.append([[Q(str(x))for x in r]for r in (B*B[J0,:].inv()).tolist()])
    U=[[[Q(x)for x in v]for v in t]for t in T]
    for (i,k,j),x in d.items():U[i][k][j]+=s*x
    v=[]
    for z in U:v.append(tuple(tuple(sum(x*y for x,y in zip(row,z[k]))for row in W)for k,W in enumerate(M)))
    assert expand(v)==expand([tuple(F[k][i]for k in 'uvw')for i in J])
    # Combine equal rational dyads before deciding whether this is a rank saving.
    def norm(v):
        t=next((x for x in v if x),None)
        return (tuple(x/t for x in v),t)if t is not None else (None,Q(0))
    V=collections.Counter()
    for t in v:
        z,s=zip(*(norm(w)for w in t))
        if all(z):V[z]+=math.prod(s)
    W=[(u,v,tuple(c*x for x in w))for (u,v,w),c in V.items()if c]
    return W
out=[];witness=None;seeds=[]
for h in R:
    if time.monotonic()>deadline:break
    J=I+h;T=compact(J)
    r0={};found=None;vecs=None
    for f in (2,1,0,None):
        V,K=directions(T,f);r0[str(f)]=K
        X=[v for v in V if any(j[0]>=14 for j in v)]
        candidates=list(X)
        if X and len(V)>1:
            for _ in range(a.mixed):
                l=rng.choice(X);r=rng.choice(V);s=rng.choice([-1,1,2,-2])
                W=dict(l)
                for j,q in r.items():W[j]=W.get(j,0)+s*q
                W={j:x for j,x in W.items()if x}
                if any(j[0]>=14 for j in W):candidates.append(W)
        for v in candidates:
            z=coeffs(T,v)
            if all(z):found=v;break
        if found:break
        if X and vecs is None:vecs=X[0]
    rec=dict(helpers=h,axes=r0,linear_exact=bool(found))
    if vecs is not None:rec['first_nontrivial_tangent']=[[list(k),str(x)]for k,x in vecs.items()]
    if found:
        rec['direction']=[[list(k),str(x)]for k,x in found.items()]
        for s in (Q(1),Q(-1),Q(1,2),Q(2)):
            Z=lift_seed(J,T,found,s)
            W=[tuple(F[k][j]for k in 'uvw')for j in range(N)if j not in set(J)]+Z
            assert expand(W)==truth
            path=f'FMM-A951-exact-Q{len(W)}-helper-tangent-seed{len(seeds)}.json'
            with Path(path).open('x')as file:
                json.dump(dict(n=F['n'],m=len(W),**{s:[[str(x)for x in v]for v in M]for s,M in zip('uvw',zip(*W))}),file,separators=(',',':'));file.write('\n')
            seeds.append(path);rec['path']=path
            if len(W)<=312:witness=path
            break
    out.append(rec)
    print(h,{f:K['moving']for f,K in r0.items()},'exact',bool(found),'witness',witness,flush=True)
    if witness:break
with Path(f'FMM-A951-helper-moving-tangent-atlas-offset{a.offset}.json').open('x')as file:
    json.dump(dict(results=out,seeds=seeds,witness=witness),file,indent=2);file.write('\n')
print('TOTAL',len(out),'exact helper-moving seeds',len(seeds),'witness',witness,flush=True)
