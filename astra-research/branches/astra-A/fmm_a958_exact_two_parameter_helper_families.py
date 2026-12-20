"""Reconstruct and rigorously verify bivariate rational helper-moving families."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=6)
p.add_argument('--offset',type=int,default=0);p.add_argument('--pairs',type=int,default=3);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a954_helper_tangent_newton_lift.py').read_text()
exec(s[s.index("s=Path('fmm_a951"):s.index('out=[];saved=[]')])
def rad(T,M,vs,prep,d):
    Mi=set(M);rows,cols,W,Jp=prep;X=[T,pack(T,d)]
    for n in range(2,5):
        h=coefficient(X,n)
        if any(k not in Mi for k in h):return None
        R=flint.fmpq_mat([[str(-h.get(i,0))]for i in M])
        v=W*flint.fmpq_mat([[R[i,0]]for i in rows])
        if Jp*v!=R:return None
        X.append(pack(T,{vs[j]:Q(str(v[i,0]))for i,j in enumerate(cols)if v[i,0]}))
    q=fit(X,maxd=1)
    if q is None:return None
    d,Y=q
    if len(Y)>3 or len(d)>2:return None
    if len(Y)==2:Y.append(pack(T,{}))
    if len(d)==1:d.append(Q(0))
    return d[1],Y
def both(A,B,c,d):
    return [[[c*x+d*y for x,y in zip(v,w)]for v,w in zip(U,V)]for U,V in zip(A,B)]
def pt(A,s,t):
    D=[Q(1),s,t,s*s,s*t,t*t]
    return [[[sum(c*A[i][j][k][l]for i,c in enumerate(D))for l in range(len(v))]for k,v in enumerate(t0)]for j,t0 in enumerate(A[0])]
def primitive(d):
    k=min(d);q=d[k];return tuple(sorted((i,x/q)for i,x in d.items()))
out=[]
for e in G[a.offset:a.offset+a.limit]:
    if time.monotonic()>deadline:break
    h=e['helpers'];J=I+h;T=compact(J);d={tuple(k):Q(x)for k,x in e['first_nontrivial_tangent']}
    M,vs,L=variables(T);prep=prepare(L)
    V,_=directions(T,None);V=[x for x in V if any(k[0]>=14 for k in x)and primitive(x)!=primitive(d)]
    x=rad(T,M,vs,prep,d);win=None
    for v in V[:a.pairs]:
        if time.monotonic()>deadline:break
        if not x:break
        y=rad(T,M,vs,prep,v)
        z=dict(d)
        for k,r in v.items():z[k]=z.get(k,0)+r
        xy=rad(T,M,vs,prep,z)
        if y is None or xy is None:continue
        c,X=x;b,Y=y
        if xy[0]!=c+b:continue
        if both(X[1],Y[1],Q(1),Q(1))!=xy[1][1]:continue
        A=[T,X[1],Y[1],X[2],both(both(xy[1][2],X[2],Q(1),Q(-1)),Y[2],Q(1),Q(-1)),Y[2]]
        expected=expand(T)
        if all(expand(pt(A,Q(s),Q(t)))=={k:v0*(1+c*s+b*t)**3 for k,v0 in expected.items()if 1+c*s+b*t}
               for s,t in itertools.product(range(7),repeat=2)):
            win=dict(denominator=[str(c),str(b)],ordering=['1','s','t','s2','st','t2'],
               numerator=[[[[str(r)for r in p]for p in t]for t in V0]for V0 in A])
            break
    out.append(dict(helpers=h,verified=win,sampled_alternates=len(V[:a.pairs])))
    print(h,'alternates',len(V[:a.pairs]),'verified bivariate',bool(win),flush=True)
with Path(f'FMM-A958-exact-two-parameter-helper-families-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),sum(bool(z['verified'])for z in out),flush=True)
