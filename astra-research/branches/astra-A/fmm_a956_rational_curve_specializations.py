"""Exhaust exact rational collision points and finite Laurent constant terms."""
import argparse,collections,itertools,json,math
from pathlib import Path
from fractions import Fraction as Q
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('--input',default='FMM-A954-helper-tangent-newton-lift.json');p.add_argument('--tag',default='0');a=p.parse_args()
s=Path('fmm_a878_mixed_axis_rational_flip_walk.py').read_text();exec(s[s.index('def norm'):s.index('def groups')])
expand_normal=expand
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));N=313
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
Z=sp.symbols('t')
P=lambda x:sp.Poly.from_list(list(reversed(x)),gens=(Z,),domain=sp.QQ)
def con(a,b,n):return [sum(a[i]*b[j-i]for i in range(len(a))if 0<=j-i<len(b))for j in range(n)]
def ratio(D,n):
    V=con(con(D,D,n),D,n);R=[]
    for i in range(n):R.append(((1 if not i else 0)-sum(V[j]*R[i-j]for j in range(1,i+1)))/V[0])
    return R
def tr(P,s,inf=False,h=None):
    if inf:return [P[h-i]if 0<=h-i<len(P)else Q(0)for i in range(h+1)]
    return [sum(P[j]*math.comb(j,i)*s**(j-i)for j in range(i,len(P)))for i in range(len(P))]
def deg(v):return max(i for i,x in enumerate(v)if x)
def val(v):return next((i for i,x in enumerate(v)if x),len(v))
def polynomial_points(Y,D):
    po=P(D);degree=len(Y)-1
    V=[[[P([Y[k][i][j][c]for k in range(degree+1)])for c in range(len(v))]for j,v in enumerate(t)]for i,t in enumerate(Y[0])]
    rats=set(Q(x)for x in po.ground_roots())
    alg=set()
    def collect(A):
        if A is None:return
        for f,e in A.factor_list()[1]:
            if f.degree()==1:rats.add(Q(-f.nth(0)/f.nth(1)))
            elif f.degree()>=2:alg.add(str(f.monic().as_expr()))
    def gcd_set(L):
        g=None
        for f in L:
            if f.is_zero:continue
            g=f if g is None else sp.gcd(g,f)
            if g.degree()==0:return g
        return g
    for A in V:
        for B in A:collect(gcd_set(B))
    for i,j in itertools.combinations(range(len(V)),2):
        G=[]
        for A,B in zip(V[i],V[j]):
            G.append(gcd_set(A[r]*B[s]-A[s]*B[r]for r,s in itertools.combinations(range(len(A)),2)))
        for A,B in itertools.combinations(G,2):
            assert not (A is None and B is None)
            collect(B if A is None else A if B is None else sp.gcd(A,B))
    return rats,alg
def term(t,c=Q(1)):
    X,Z=zip(*(norm(v)for v in t));return tuple(X)+(c*math.prod(Z),)
def constant(Y,D,s,inf=False):
    deg0=max(len(Y)-1,len(D)-1)
    D0=tr(D,s,inf,h=deg0);p=val(D0);D0=D0[p:]
    R=[];stat=collections.Counter();sing=[]
    for i,t in enumerate(Y[0]):
        X=[[tr([Y[k][i][j][c]for k in range(len(Y))],s,inf,h=deg0)for c in range(len(v))]for j,v in enumerate(t)]
        ji=[min(val(w)for w in v)for v in X];order=sum(ji)-3*p
        stat[order]+=1
        if order>0:continue
        L=-order
        b=ratio(D0,L+1)
        V=[[tuple(w[j+k]if j+k<len(w)else Q(0)for w in v)for k in range(L+1)]for j,v in zip(ji,X)]
        for a,b0,c in itertools.product(range(L+1),repeat=3):
            qi=L-a-b0-c
            if qi<0:continue
            t0=term([V[0][a],V[1][b0],V[2][c]],b[qi])
            if t0[3]:
                R.append(t0)
                if order<0:sing.append(t0)
    return R,dict(stat),sing
def expand_phys(T):
    A=collections.Counter()
    for Z in T:
        X=[[(i,x)for i,x in enumerate(v)if x]for v in Z]
        for (i,u),(j,v),(k,w) in itertools.product(*X):A[i,j,k]+=u*v*w
    return {i:x for i,x in A.items()if x}
def lift(T,S,tag):
    Map=[]
    for k in 'uvw':
        A=sp.Matrix([F[k][i]for i in S]).T;B=sp.Matrix.hstack(*A.columnspace());J0=list(B.T.rref()[1])
        Map.append([[Q(str(x))for x in r]for r in (B*B[J0,:].inv()).tolist()])
    R=[]
    for u,v,w,c in T:
        t=[u,v,tuple(c*y for y in w)]
        R.append(tuple(tuple(sum(x*y for x,y in zip(row,t[k]))for row in W)for k,W in enumerate(Map)))
    K=set(S)
    W=[tuple(F[k][i]for k in 'uvw')for i in range(313)if i not in K]+R
    assert expand_phys(W)=={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
    file=f'FMM-A956-Q-full-rank{len(W)}-specialized-{tag}.json'
    with Path(file).open('x')as f:json.dump(dict(n=F['n'],m=len(W),**{s:[[str(x)for x in v]for v in M]for s,M in zip('uvw',zip(*W))}),f,separators=(',',':'));f.write('\n')
    return file
out=[];w=None;captured=[]
for ix,R in enumerate(json.load(open(a.input))):
    if 'verified_curve'not in R:continue
    V=R['verified_curve'];D=list(map(Q,V['denominator']))
    Y=[[[list(map(Q,v))for v in t]for t in M]for M in V['factor_numerator']]
    T0=expand_normal([term(t)for t in Y[0]])
    points,algebraic=polynomial_points(Y,D)
    S=[]
    for x in sorted(points)+[None]:
        f,stat,sing=constant(Y,D,x or Q(0),inf=x is None)
        Z0=merge(f)
        assert expand_normal(Z0)==T0
        S.append(dict(parameter=str(x)if x is not None else 'infinity',rank1_before=len(f),rank1_after=len(Z0),valuation=stat))
        if x is None or sum(c*x**i for i,c in enumerate(D))==0:
            captured.append(dict(helpers=R['helpers'],parameter=str(x),terms=Z0,
                                 singular_constant=merge(sing),valuation=stat))
        if len(Z0)<=18:
            w=lift(Z0,I+R['helpers'],f'{a.tag}-{ix}')
            print('VERIFIED',w,flush=True);break
    print(R['helpers'],'points',S,'algebraic candidates',sorted(algebraic),flush=True)
    out.append(dict(helpers=R['helpers'],points=S,algebraic=sorted(algebraic)))
    if w:break
with Path(f'FMM-A956-rational-curve-specializations-{a.tag}.json').open('x')as f:
    json.dump(dict(results=out,witness=w,pole_tensors=captured),f,separators=(',',':'),default=str);f.write('\n')
print('TOTAL',len(out),'witness',w,flush=True)
