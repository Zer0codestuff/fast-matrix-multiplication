"""Find every rational parameter where an exact helper-moving affine line compresses."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--offset',type=int,default=0)
p.add_argument('--limit',type=int,default=50);p.add_argument('--mixed',type=int,default=12);opt=p.parse_args()
deadline=time.monotonic()+opt.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text()
a=opt
exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
expand_phys=expand
s=Path('fmm_a878_mixed_axis_rational_flip_walk.py').read_text()
exec(s[s.index('def norm'):s.index('def groups')])
def roots(a,b,c):
    if not c:
        if b:return {-a/b}
        return set()
    q=b*b-4*a*c
    if q<0:return set()
    x,y=math.isqrt(q.numerator),math.isqrt(q.denominator)
    if x*x!=q.numerator or y*y!=q.denominator:return set()
    d=Q(x,y);return {(-b+d)/(2*c),(-b-d)/(2*c)}
def prop(A,B):
    A,c=norm(A);B,d=norm(B)
    return not c or not d or A==B
def findroots(A,B,C,D):
    # (A+t B)^ (C+t D)=0, homogeneous including zero vectors.
    for i,j in itertools.combinations(range(len(A)),2):
        a=A[i]*C[j]-A[j]*C[i]
        b=A[i]*D[j]+B[i]*C[j]-A[j]*D[i]-B[j]*C[i]
        c=B[i]*D[j]-B[j]*D[i]
        if a or b or c:
            return {t for t in roots(a,b,c)if
                    prop([v+t*w for v,w in zip(A,B)],[v+t*w for v,w in zip(C,D)])}
    return None
def zeroes(A,B):
    for a,b in zip(A,B):
        if b:
            t=-Q(a)/b
            return {t} if all(a+t*b==0 for a,b in zip(A,B))else set()
        if a:return set()
    return set()
def candidates(T,V):
    out=set()
    for A,B in zip(T,V):
        for u,v in zip(A,B):out|=zeroes(u,v)
    for i,j in itertools.combinations(range(len(T)),2):
        R=[findroots(T[i][k],V[i][k],T[j][k],V[j][k])for k in range(3)]
        for a,b in itertools.combinations(R,2):
            assert not(a is None and b is None),"original packet had a directly mergeable pair"
            if a is None:out|=b
            elif b is None:out|=a
            else:out |= a&b
    return out-{Q(0)}
def lift(T,S):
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
    assert expand_phys(W)==truth
    file=f'FMM-A952-Q-full-rank{len(W)}-collision-parameter.json'
    with Path(file).open('x')as f:json.dump(dict(n=F['n'],m=len(W),**{s:[[str(x)for x in v]for v in M]for s,M in zip('uvw',zip(*W))}),f,separators=(',',':'));f.write('\n')
    return file
def primitive(d):
    k=min(d);q=d[k];return tuple(sorted((i,x/q)for i,x in d.items()))
F0=json.load(open('FMM-A951-helper-moving-tangent-atlas-offset0.json'))
E0={tuple(t['helpers']):t for t in F0['results']}
out=[];win=None
for h in R:
    if time.monotonic()>deadline:break
    J=I+h;T=compact(J);E=E0.get(tuple(h),{});S=set();tested=0;good=0;param=0
    z0=E.get('direction')
    W=[]
    if z0:W.append({tuple(k):Q(x)for k,x in z0})
    for f in (2,1,0,None):
        L,_=directions(T,f);K=[x for x in L if any(k[0]>=14 for k in x)]
        W.extend(K)
        if K and len(L)>1:
            for _ in range(opt.mixed):
                v,w=rng.choice(K),rng.choice(L);u=dict(v);coef=rng.choice([1,-1,2,-2])
                for k,x in w.items():u[k]=u.get(k,0)+coef*x
                u={k:x for k,x in u.items()if x}
                if any(k[0]>=14 for k in u):W.append(u)
    for d in W:
        k=primitive(d)
        if k in S:continue
        S.add(k);tested+=1
        if not all(coeffs(T,d)):continue
        good+=1
        V=[[[Q(0)for x in v]for v in w]for w in T]
        for (i,k,j),x in d.items():V[i][k][j]=x
        C=candidates(T,V);param+=len(C)
        for t in C:
            W=[]
            for A,B in zip(T,V):
                X,c=zip(*(norm([Q(x)+t*y for x,y in zip(a,b)])for a,b in zip(A,B)))
                if math.prod(c):W.append(tuple(X)+(math.prod(c),))
            W=merge(W)
            if len(W)<=18:
                win=lift(W,J);print('VERIFIED',win,h,'parameter',t,flush=True);break
        if win:break
    print(h,'directions',tested,'exact affine families',good,'collision parameters',param,flush=True)
    out.append(dict(helpers=h,directions=tested,affine=good,collision_parameters=param))
    if win:break
with Path(f'FMM-A952-all-affine-collision-parameters-offset{opt.offset}.json').open('x')as f:
    json.dump(dict(results=out,witness=win),f,indent=2);f.write('\n')
print('TOTAL',len(out),'directions',sum(r['directions']for r in out),'affine',sum(r['affine']for r in out),'collisions',sum(r['collision_parameters']for r in out),'witness',win,flush=True)
