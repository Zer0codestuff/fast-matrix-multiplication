from fractions import Fraction as F
import math, random, json
from collections import Counter
rng=random.Random(938177); stats=Counter()
P=300; S=1<<P
def q(a):return round(F(a)*S)
def dx(a):return F(a,S)
def mul(a,b):return (a*b+S//2)//S
def div(a,b):
    if b<0:a=-a;b=-b
    return (a*S+b//2)//b
def sr(a):
    assert a>=0
    return math.isqrt(a*S)
def dot(a,b): return sum(mul(x,y) for x,y in zip(a,b))
def mm(A,B):return [[dot(a,b) for b in zip(*B)] for a in A]
def tr(A):return [list(x) for x in zip(*A)]
def mv(A,x):return [dot(a,x) for a in A]
def I(n):return [[S*int(i==j) for j in range(n)] for i in range(n)]
def diag(d):return [[d[i] if i==j else 0 for j in range(len(d))] for i in range(len(d))]
def exact_mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def verify(A,Q,d,tol,label):
    # Literal rational residual and orthogonality certificate of actual stored dyadic bank.
    V=[[dx(x) for x in r] for r in Q]; D=[dx(x) for x in d]
    T=exact_mm(V,[[D[i]*x for x in r] for i,r in enumerate(tr(V))])
    G=exact_mm(tr(V),V); n=len(A)
    assert sum((dx(A[i][j])-T[i][j])**2 for i in range(n) for j in range(n)) <= tol**2,(label,'residual')
    assert sum((G[i][j]-int(i==j))**2 for i in range(n) for j in range(n)) <= (tol/4)**2,(label,'orth')
    stats[label+'_residual_entries']+=n*n
    stats[label+'_orthogonal_entries']+=n*n
class Cauchy:
    def __init__(self,x,w,B=64,degree=220,cut=None):
        self.x=x;self.w=w;self.s=degree;self.cut=cut or q(F(1,2**60))
        assert all(abs(t)<=B*S for t in x)
        self.root=self.build(tuple(range(len(x))),0,B*S)
    def build(self,idx,c,r):
        if not idx:return None
        if len(idx)==1:
            return (idx,c,r,None,None,None)
        selfmom=[0]*self.s
        for i in idx:
            t=div(self.x[i]-c,r)
            assert abs(t)<=S
            a=S
            for j in range(self.s):
                selfmom[j]+=mul(self.w[i],a)
                a=mul(a,t)
                stats['fixed_moment_products']+=2
        if r<=self.cut:
            return (idx,c,r,selfmom,None,None)
        r2=r//2; assert r2>0
        L=tuple(i for i in idx if self.x[i]<c); R=tuple(i for i in idx if self.x[i]>=c)
        return (idx,c,r,selfmom,self.build(L,c-r2,r2),self.build(R,c+r2,r2))
    def eval(self,y,l):
        def rec(N):
            if N is None:return 0
            idx,c,r,M,L,R=N
            if len(idx)==1:
                a=self.x[idx[0]]-y; assert a
                z=div(self.w[idx[0]],a)
                if l==2:z=div(z,a)
                stats['direct_singleton_sums']+=1
                return z
            if abs(y-c)>=2*r:
                u=div(r,y-c);a=S;z=0
                for j,m in enumerate(M):
                    z+=mul(m,a)*(j+1 if l==2 else 1); a=mul(a,u)
                    stats['fixed_geometric_products']+=2
                t=div(z,y-c)
                stats['accepted_moments']+=1
                return -t if l==1 else div(t,y-c)
            assert L is not None or R is not None
            return rec(L)+rec(R)
        return rec(self.root)
# Near and far signed Cauchy sums including clustered dyadic nodes; exact rational direct comparator.
for j in range(24):
    B=4
    x=[q(F(rng.randint(-130,130),2**6)) for _ in range(17)]
    # add a tight cluster at a random center, duplicate points allowed
    x.extend([q(F(1,8)+F(k,2**42)) for k in range(4)])
    w=[q(F(rng.randint(-32,32),2**5)) for _ in x]
    ys=[q(F(rng.randint(-120,120),64)+F(1,2**39)) for _ in range(12)]
    assert min(abs(y-t) for y in ys for t in x)>q(F(1,2**45))
    C=Cauchy(x,w,B,200,q(F(1,2**55)))
    for y in ys:
        for l in (1,2):
            v=dx(C.eval(y,l))
            truth=sum((dx(a)/(dx(t-y)**l) for a,t in zip(w,x)),F(0))
            assert abs(v-truth)<=F(1,2**90)
            stats['exact_cauchy_comparisons']+=1
def update(d,z,rho):
    n=len(d); tau=q(F(1,2**11)); B=64;g=q(F(1,2**54));xi=q(F(1,2**116));eta=q(F(1,2**165))
    order=sorted(range(n),key=lambda j:d[j]); d0=[d[j] for j in order];z0=[z[j] for j in order]
    groups=[]
    for i in range(n):
        if not groups or d0[i]-d0[i-1]>=tau:groups.append([])
        groups[-1].append(i)
    H=I(n); di=d0[:];act=[];zap=[];weights=[]
    for G in groups:
        for i in G:di[i]=d0[G[0]]
        norm2=sum(z0[i]**2 for i in G)
        if norm2<tau**2:
            stats['dropped_groups']+=1
            continue
        r=G[0]; a=math.isqrt(norm2); sg=1 if z0[r]>=0 else -1
        u={j:z0[j]+(sg*a if j==r else 0) for j in G};h=2*div(S,sum(mul(v,v) for v in u.values()))
        for i in G:
            for j in G:H[i][j]-=mul(h,mul(u[i],u[j]))
        act.append(r);zap.append(-sg*a);weights.append((norm2+S//2)//S)
        if len(G)>1:stats['rotated_cluster_groups']+=1
    rest=[j for j in range(n) if j not in act]; poles=[di[j] for j in act];m=len(act)
    roots=[]
    if m==1: roots=[poles[0]+rho*weights[0]]
    elif m>=2:
        br=[(poles[j]+2*g,poles[j+1]-2*g) for j in range(m-1)]
        if rho==1:br.append((poles[-1]+2*g,B*S))
        else:br=[(-B*S,poles[0]-2*g)]+br
        C=Cauchy(poles,weights,B,240,q(F(1,2**60)))
        for lo,hi in br:
            assert lo<hi
            while hi-lo>xi:
                mid=(lo+hi)//2
                fv=rho*S+C.eval(mid,1)
                # Independent exact sign/near-root check against literal weights:
                ex=F(rho)+sum((dx(w)/dx(p-mid) for p,w in zip(poles,weights)),F(0))
                assert abs(dx(fv)-ex)<=dx(eta)
                stats['secular_evaluations']+=1
                if abs(fv)<=2*eta:
                    lo=hi=mid;break
                assert (fv>0)==(ex>0)
                if fv>0:hi=mid
                else:lo=mid
            roots.append((lo+hi)//2)
    W=[[0]*n for _ in range(n)]
    prec=[]
    if m==1: W[act[0]][0]=S;prec=[S]
    elif m>=2:
        C2=Cauchy(poles,weights,B,240,q(F(1,2**60)))
        for i,l in enumerate(roots):
            r2=C2.eval(l,2); exact=sum(dx(w)/dx(p-l)**2 for p,w in zip(poles,weights))
            assert abs(dx(r2)-exact)<F(1,2**130)
            assert r2>0
            a=div(S,sr(r2));prec.append(a)
            for j,p in enumerate(poles):W[act[j]][i]=mul(div(zap[j],p-l),a)
            stats['squared_normalizations']+=1
        # Apply the same active transform via both shifted Cauchy orientations;
        # compare against actual stored-entry contractions, not exact eigenvectors.
        v=[q(F(rng.randint(-7,7),8)) for _ in range(m)]
        C1=Cauchy(poles,[mul(a,b) for a,b in zip(zap,v)],B,240,q(F(1,2**60)))
        C2=Cauchy(roots,[mul(a,b) for a,b in zip(prec,v)],B,240,q(F(1,2**60)))
        for i in range(m):
            lhs=mul(prec[i],C1.eval(roots[i],1))
            rhs=sum(mul(W[act[j]][i],v[j]) for j in range(m))
            assert abs(lhs-rhs)<q(F(1,2**110))
            lhs=-mul(zap[i],C2.eval(poles[i],1))
            rhs=sum(mul(W[act[i]][j],v[j]) for j in range(m))
            assert abs(lhs-rhs)<q(F(1,2**110))
            stats['implicit_action_controls']+=2
    for i,j in enumerate(rest):W[j][m+i]=S
    ds=roots+[di[j] for j in rest]; T=mm(H,W); V=[[0]*n for _ in range(n)]
    for i,j in enumerate(order):V[j]=T[i]
    p=sorted(range(n),key=lambda i:ds[i]);D=[ds[i] for i in p];V=[[r[i] for i in p] for r in V]
    A=diag(d)
    for i in range(n):
        for j in range(n):A[i][j]+=rho*mul(z[i],z[j])
    verify(A,V,D,F(1,32),'rankone')
    stats['rankone_updates']+=1
    return D,V
# Exact clusters, near clusters, tiny discarded z, active near poles, both update signs.
for rho in (-1,1):
    for d,z in [
      ([0,0,F(1,2**13),F(1,2),1], [1,F(1,2),F(-1,4),F(1,8),F(1,2**13)]),
      ([-1,F(-1,2),0,F(1,2),1],[F(1,2**10),-1,F(1,2**10),F(1,4),F(1,16)]),
      ([0,1,1],[0,0,0]),
      ([0,1,1],[0,1,1]),
      ([F(-3,4),F(-2,3),0,F(1,3)],[F(1,8),F(1,8),F(1,8),F(1,8)])]:
        update(list(map(q,d)),list(map(q,z)),rho)
# Sparse merge on actual branching tree induced submatrices. Each current transform
# is constructed by fixed-grid signed rank-one updates, not a dense eigensolver.
for n in (3,5,7):
    A=diag([q(F(rng.randint(-8,8),16)) for i in range(n)])
    child=[[] for i in range(n)]
    for i in range(1,n):
        j=(i-1)//2;child[j].append(i);a=q(F(rng.randint(-4,4),16));A[i][j]=A[j][i]=a
    def solve(v):
        parts=[solve(j) for j in child[v]]
        ix=sum([t[0] for t in parts],[])+[v];m=len(ix); Q=I(m); d=[]
        at=0
        for _,ds,U in parts:
            d+=ds;k=len(ds)
            for i in range(k):
                for j in range(k):Q[at+i][at+j]=U[i][j]
            at+=k
        d.append(A[v][v])
        b=[A[i][v] if i!=v else 0 for i in ix];e=[0]*(m-1)+[S]
        if any(b):
            c=sr(S//2)
            for sg in (1,-1):
                u=[mul(c,x+sg*y) for x,y in zip(e,b)];z=mv(tr(Q),u)
                d,V=update(d,z,sg);Q=mm(Q,V)
        B=[[A[i][j] for j in ix] for i in ix]
        verify(B,Q,d,F(1,8),'tree_merge')
        return ix,d,Q
    solve(0);stats['tree_systems']+=1
# Exact complex phase covariance on rational unit-circle phases, no complex floats.
phases=[(F(1),F(0)),(F(3,5),F(4,5)),(F(-5,13),F(12,13)),(F(0),F(-1))]
def cm(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cj(a):return (a[0],-a[1])
for a in phases:
    assert cm(a,cj(a))==(1,0)
    for b in phases:
        z=(a[0]*F(2,7),a[1]*F(2,7));w=(b[0]*F(5,9),b[1]*F(5,9))
        val=cm(z,cj(w));rot=cm(cm(cj(a),val),b)
        assert rot==(F(10,63),0);stats['complex_phase_controls']+=1
# Literal complex dyadic input rank-one updates using exact rational phase witnesses
# and actual approximate dyadic phase multipliers on the real active basis.
def cadd(a,b):return (a[0]+b[0],a[1]+b[1])
def csub(a,b):return (a[0]-b[0],a[1]-b[1])
def cn(a):return a[0]**2+a[1]**2
def cmm(A,B):
    return [[__import__('functools').reduce(cadd,(cm(x,y) for x,y in zip(a,b)),(F(0),F(0)))for b in zip(*B)]for a in A]
for rho in (-1,1):
    raw=[(3,4),(-5,12),(0,-7),(8,-15)]
    z=[(F(a,32),F(b,32))for a,b in raw]
    mags=[F(math.isqrt(a*a+b*b),32)for a,b in raw]
    d=list(map(q,[F(-1,2),0,F(1,2),1]));ds,U=update(d,list(map(q,mags)),rho)
    Q=[[(dx(mul(q(z[i][0]/mags[i]),U[i][j])),dx(mul(q(z[i][1]/mags[i]),U[i][j])))for j in range(len(d))]for i in range(len(d))]
    QT=[[cj(x)for x in r]for r in zip(*Q)]
    A=[[cadd((dx(d[i]) if i==j else F(0),F(0)),tuple(rho*x for x in cm(z[i],cj(z[j]))))for j in range(len(d))]for i in range(len(d))]
    Z=cmm(Q,[[tuple(dx(ds[i])*x for x in v)for v in r]for i,r in enumerate(QT)])
    W=cmm(QT,Q)
    assert sum(cn(csub(A[i][j],Z[i][j]))for i in range(len(d))for j in range(len(d)))<F(1,32)**2
    assert sum(cn(csub(W[i][j],(F(int(i==j)),F(0))))for i in range(len(d))for j in range(len(d)))<F(1,128)**2
    stn=len(d)**2
    stats['actual_complex_update_residuals']+=stn;stats['actual_complex_update_unitarity']+=stn
print(json.dumps(dict(sorted(stats.items())),indent=2,sort_keys=True))
