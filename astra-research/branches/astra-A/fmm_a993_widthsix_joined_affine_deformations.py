"""Look for a true bridge beyond the certified 19-product chart."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=30)
p.add_argument('--offset',type=int,default=0);p.add_argument('--mixed',type=int,default=25);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a952_all_affine_collision_parameters.py').read_text()
exec(s[s.index('expand_phys=expand'):s.index('F0=json.load')])
def lift20(T,S,label):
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
    file=f'FMM-A993-Q-full-rank{len(W)}-{label}.json'
    with Path(file).open('x')as f:json.dump(dict(n=F['n'],m=len(W),**{s:[[str(x)for x in v]for v in M]for s,M in zip('uvw',zip(*W))}),f,separators=(',',':'));f.write('\n')
    return file
def iprim(x):
    g=math.gcd(*x)*(1 if next(u for u in x if u)>0 else -1)
    return tuple(u//g for u in x)
P0=[[iprim(x)for x in F[k]]for k in 'uvw']
B0=[[sum(1<<j for j,u in enumerate(x)if u)for x in F[k]]for k in 'uvw']
def choose(h):
    J=I+h;Rows=[[F[k][i]for i in J]for k in 'uvw']
    base=[flint.nmod_mat(L,101).rank()for L in Rows]
    Q0=[{P[i]for i in J}for P in P0]
    scores=[]
    def pattern(i):
        inc=[flint.nmod_mat(L+[F[k][i]],101).rank()-z for L,k,z in zip(Rows,'uvw',base)]
        contact=sum(P[i]in D for P,D in zip(P0,Q0))
        visible=sum(bool(P[i]&P[t])for P in B0 for t in J)
        return sum(inc),-contact,-visible
    for i in range(313):
        if i not in J:scores.append((pattern(i),i))
    return sorted(scores)
B=[[17,236,243,244,249],[17,236,243,248,249],[17,242,243,245,249]]
out=[];win=None
K0=[choose(h)for h in B]
K1=[(B[i],V[k])for k in range(a.offset,a.offset+a.limit)for i,V in enumerate(K0)]
for h,(score,j)in K1:
    if time.monotonic()>deadline:break
    J=I+h+[j];T=compact(J);N=len(T);C0=collections.Counter();path=None;ds=[];best=[]
    for ax in (None,2,1,0):
        if time.monotonic()>deadline:break
        V,_=directions(T,ax);V0=[v for v in V if any(i==N-1 for i,k,q in v)]
        C0['moving_'+str(ax)]+=len(V0)
        ds.extend(V0)
        for _ in range(a.mixed):
            if not V0:break
            x,y=rng.choice(V0),rng.choice(V);s=rng.choice([-2,-1,1,2])
            z=dict(x)
            for k,q in y.items():z[k]=z.get(k,0)+s*q
            z={k:q for k,q in z.items()if q}
            if any(k[0]==N-1 for k in z):ds.append(z)
    S=set();nonaff=[]
    for d in ds:
        if time.monotonic()>deadline:break
        k=primitive(d)
        if k in S:continue
        S.add(k);touched=len(set(i for i,k,q in d));C0['examined']+=1
        if not all(coeffs(T,d)):
            if not nonaff or touched>nonaff[0][0]:nonaff=[(touched,[[list(k),str(x)]for k,x in d.items()])]
            continue
        C0['affine']+=1
        if touched>=3:C0['affine_three_or_more']+=1
        V=[[[Q(0)for x in v]for v in w]for w in T]
        for (i,k,z),q in d.items():V[i][k][z]=q
        P=candidates(T,V);C0['collision_parameters']+=len(P)
        for t in (P or {Q(-1)}):
            W=[]
            for A,B in zip(T,V):
                X,c=zip(*(norm([Q(x)+t*y for x,y in zip(q,w)])for q,w in zip(A,B)))
                if math.prod(c):W.append(tuple(X)+(math.prod(c),))
            W=merge(W)
            if len(W)<N:
                win=lift20(W,J,f'sixth{j}-packet{out.index(h) if h in out else len(out)}')
                print('VERIFIED',win,h,j,'parameter',t,flush=True);break
            if touched>=4 and not path:
                path=lift20(W,J,f'sixth{j}-seed{len(out)}')
        if win:break
    out.append(dict(helpers=[*h,j],base=h,sixth=j,offset_score=score,stats=dict(C0),seed=path,best_non_affine=nonaff))
    print(h,j,score,dict(C0),path,'witness',win,flush=True)
    if win:break
with Path(f'FMM-A993-widthsix-affine-deformations-offset{a.offset}.json').open('x')as file:
    json.dump(dict(results=out,witness=win),file,indent=2);file.write('\n')
print('TOTAL',len(out),'new seed charts',sum(bool(x['seed'])for x in out),'witness',win,flush=True)
