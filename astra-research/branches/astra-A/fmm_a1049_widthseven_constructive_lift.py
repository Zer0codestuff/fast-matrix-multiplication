"""A second helper attached to a genuinely changed six-helper rational seed."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=12)
p.add_argument('--offset',type=int,default=0);p.add_argument('--mixed',type=int,default=18);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a952_all_affine_collision_parameters.py').read_text()
exec(s[s.index('expand_phys=expand'):s.index('F0=json.load')])
s=Path('fmm_a993_widthsix_joined_affine_deformations.py').read_text()
exec(s[s.index('def lift20('):s.index('def iprim(')].replace('FMM-A993-Q-full','FMM-A1049-Q-full'))
E=[z for f in glob.glob('FMM-A993-widthsix-affine-deformations-offset*.json')for z in json.load(open(f))['results']if z['seed']]
def cnorm(v):
    u=next(x for x in v if x);return tuple(x/u for x in v)
def matmod(A):
    return [[x.numerator*pow(x.denominator,-1,101)%101 for x in v]for v in A]
def pick(h,W):
    J=set(I+h);R=[[tuple(Q(x)for x in Z)for Z in W[k][293:]]for k in 'uvw']
    X=[{cnorm(v)for v in A}for A in R]
    U0=[matmod(A)for A in R];dims=[flint.nmod_mat(A,101).rank()for A in U0]
    V=[]
    for i in range(313):
        if i in J:continue
        support=sum(cnorm(tuple(Q(x)for x in F[k][i]))in A for k,A in zip('uvw',X))
        rank=sum(flint.nmod_mat(A+[F[k][i]],101).rank()-d for A,k,d in zip(U0,'uvw',dims))
        V.append((rank,-support,i))
    return sorted(V)
Pool=[]
for e in E:
    W=json.load(open(e['seed']));V=pick(e['helpers'],W)
    Pool.extend((z[1],z[0],z[2],e,W)for z in V[a.offset:a.offset+a.limit])
out=[];win=None
for _,__,j,e,W in Pool:
    if time.monotonic()>deadline:break
    J=I+e['helpers']+[j];C=[list(sp.Matrix([F[k][i]for i in J]).rref()[1])for k in 'uvw']
    R=[tuple(tuple(Q(W[k][i][v])for v in q)for k,q in zip('uvw',C))for i in range(293,313)]
    R.append(tuple(tuple(Q(F[k][j][v])for v in q)for k,q in zip('uvw',C)))
    assert expand_phys(R)==expand_phys(compact(J))
    T=R;d0=collections.Counter();ds=[];best=None;candidate=None
    for ax in (None,2,1,0):
        if time.monotonic()>deadline:break
        V,_=directions(T,ax);Z=[v for v in V if any(i==20 for i,k,q in v)]
        d0['new'+str(ax)]+=len(Z);ds.extend(Z)
        for t in range(a.mixed):
            if not Z:break
            x,y=rng.choice(Z),rng.choice(V);s=rng.choice([1,-1,2,-2]);w=dict(x)
            for k,q in y.items():w[k]=w.get(k,0)+s*q
            w={k:v for k,v in w.items()if v}
            if w and any(i==20 for i,k,q in w):ds.append(w)
    Seen=set()
    for d in ds:
        if time.monotonic()>deadline:break
        p=primitive(d)
        if p in Seen:continue
        Seen.add(p);d0['tested']+=1
        moves=len({i for i,k,j in d})
        if not all(coeffs(T,d)):
            if best is None or best['moves']<moves:best=dict(moves=moves,direction=[[list(t),str(q)]for t,q in d.items()])
            continue
        d0['affine']+=1
        V=[[[Q(0)for x in q]for q in t]for t in T]
        for (i,k,z),q in d.items():V[i][k][z]=q
        P=candidates(T,V);d0['parameters']+=len(P)
        for t in (P or {Q(-1)}):
            W0=[]
            for A,B in zip(T,V):
                X,c=zip(*(norm([Q(x)+t*y for x,y in zip(p,q)])for p,q in zip(A,B)))
                if math.prod(c):W0.append(tuple(X)+(math.prod(c),))
            W0=merge(W0)
            if len(W0)<21:
                win=lift20(W0,J,f'seventh{j}-seed{len(out)}');print('VERIFIED',win,flush=True);break
            if moves>=4 and candidate is None:
                candidate=lift20(W0,J,f'seventh{j}-seed{len(out)}')
        if win:break
    out.append(dict(helpers=[*e['helpers'],j],seventh=j,parent_seed=e['seed'],counts=dict(d0),candidate=candidate,
                    best_nonlinear=best,witness=win))
    print(e['helpers'],j,dict(d0),candidate,win,flush=True)
    if win:break
with Path(f'FMM-A1049-widthseven-lift-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),sum(x['candidate']is not None for x in out),'witness',win,flush=True)
