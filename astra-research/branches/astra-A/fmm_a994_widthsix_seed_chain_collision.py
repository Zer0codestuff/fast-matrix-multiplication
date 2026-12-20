"""Rebase and follow second-step exact deformations of six-helper seeds."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=8)
p.add_argument('--offset',type=int,default=0);p.add_argument('--mixed',type=int,default=55);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a962_joint_same_axis_group_contacts.py').read_text();exec(s[s.index("s=Path('fmm_a951"):s.index('E=json.load')])
raw=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text()
exec(raw[raw.index('def expand('):raw.index('def compact(')].replace('def expand(', 'def expand_phys('))
s=Path('fmm_a993_widthsix_joined_affine_deformations.py').read_text();exec(s[s.index('def lift20('):s.index('def iprim(')])
E=[z for f in glob.glob('FMM-A993-widthsix-affine-deformations-offset*.json')for z in json.load(open(f))['results']if z['seed']]
if not E and Path('FMM-A993-Q-full-rank313-sixth242-seed4.json').exists():
    E=[dict(helpers=[17,236,243,248,249,242],seed='FMM-A993-Q-full-rank313-sixth242-seed4.json')]
out=[];win=None
for e in E[:a.limit]:
    if time.monotonic()>deadline:break
    W=json.load(open(e['seed']));S=I+e['helpers'];J0=[list(sp.Matrix([F[k][i]for i in S]).rref()[1])for k in 'uvw']
    Z=[tuple(tuple(Q(W[k][i][j])for j in J)for k,J in zip('uvw',J0))for i in range(293,313)]
    bench=expand_phys(compact(S));assert expand_phys(Z)==bench
    T=tuple(prim(t)for t in Z);G=groups0(T);counts=collections.Counter();paths=[]
    for g in G:
        if len(g.I)>g.A.cols:
            TT=join(T,g.material(g.M),g.I)
            if len(TT)<20:
                assert expand(TT)==expand(T);win=lift20(TT,S,'chain-intragroup');break
        for i,t in enumerate(T):
            if i in g.I:continue
            R0=g.both({k:vec(t[k])for k in g.p})
            if R0 is not None:
                TT=join(T,R0,g.I)
                if len(TT)<20:
                    assert expand(TT)==expand(T);win=lift20(TT,S,'chain-mutual-contact');break
            for k in g.p:
                R0=g.one(k,vec(t[k]))
                if R0:counts['group_exposure']+=1
        if win:break
    if not win:
        R0=mix(T,G)
        if R0 is not None:
            assert len(R0)<20 and expand(R0)==expand(T);win=lift20(R0,S,'chain-two-groups')
    if not win:
        ds=[]
        for k in (None,2,1,0):
            if time.monotonic()>deadline:break
            L,_=directions(Z,k);U=[z for z in L if any(i>=14 for i,q,x in z)]
            ds.extend(U);counts['directions_'+str(k)]+=len(U)
            for _ in range(a.mixed):
                if not U:break
                u,v=rng.choice(U),rng.choice(L);t=rng.choice((-2,-1,1,2))
                w=dict(u)
                for j,q in v.items():w[j]=w.get(j,0)+t*q
                w={k:v for k,v in w.items()if v}
                if w and any(i>=14 for i,q,x in w):ds.append(w)
        S0=set()
        for d in ds:
            if time.monotonic()>deadline:break
            q0=primitive(d)
            if q0 in S0:continue
            S0.add(q0)
            if not all(coeffs(Z,d)):continue
            counts['exact_affine']+=1
            V=[[[Q(0)for x in r]for r in p]for p in Z]
            for (i,k,j),q in d.items():V[i][k][j]=q
            U=candidates(Z,V);counts['collisions']+=len(U)
            for t in U:
                R=[]
                for A,B in zip(Z,V):
                    X,c=zip(*(norm([Q(x)+t*y for x,y in zip(p,q)])for p,q in zip(A,B)))
                    if math.prod(c):R.append(tuple(X)+(math.prod(c),))
                R=merge(R)
                if len(R)<20:
                    assert expand(R)==expand(T);win=lift20(R,S,'chain-affine-collision');break
            if win:break
    print(e['helpers'],dict(counts),win,flush=True)
    out.append(dict(helpers=e['helpers'],seed=e['seed'],counts=dict(counts),witness=win))
    if win:break
with Path(f'FMM-A994-widthsix-seed-chain-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),'witness',win,flush=True)
