"""Compose exact affine deformations after moving a helper, then seek rank collisions."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--offset',type=int,default=0)
p.add_argument('--limit',type=int,default=50);p.add_argument('--mixed',type=int,default=8);opt=p.parse_args()
deadline=time.monotonic()+opt.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();a=opt
exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
expand_phys=expand
s=Path('fmm_a952_all_affine_collision_parameters.py').read_text()
exec(s[s.index("s=Path('fmm_a878"):s.index('F0=json.load')])
E=json.load(open('FMM-A951-helper-moving-tangent-atlas-offset0.json'))['results']
F1={tuple(t['helpers']):t for t in E if t.get('direction')}
def dense(T,d):
    V=[[[Q(0)for x in v]for v in w]for w in T]
    for (i,k,j),x in d.items():V[i][k][j]=x
    return V
def move0(T,V,t):
    return [tuple(tuple(Q(x)+t*y for x,y in zip(a,b))for a,b in zip(A,B))for A,B in zip(T,V)]
def prepare(T,V,t):
    S=[]
    for A,B in zip(T,V):
        X,c=zip(*(norm([Q(x)+t*y for x,y in zip(a,b)])for a,b in zip(A,B)))
        if math.prod(c):S.append(tuple(X)+(math.prod(c),))
    return merge(S)
out=[];win=None
for h in R:
    if time.monotonic()>deadline:break
    T=compact(I+h);good=[];S=set();stats=collections.Counter()
    if tuple(h)in F1:good.append({tuple(k):Q(x)for k,x in F1[tuple(h)]['direction']})
    for f in (2,1,0,None):
        L,_=directions(T,f)
        for t in L:
            if any(j[0]>=14 for j in t)and all(coeffs(T,t))and primitive(t)not in S:
                S.add(primitive(t));good.append(t)
    Z=list({primitive(t):t for t in good}.values())
    for i,d in enumerate(Z[:4]):
        if time.monotonic()>deadline:break
        V=dense(T,d)
        for x in (Q(1),Q(-1),Q(1,2),Q(2)):
            if time.monotonic()>deadline:break
            W=move0(T,V,x)
            if any(not all(any(z)for z in t)for t in W):
                QW=prepare(T,V,x)
                if len(QW)<=18:win=lift(QW,I+h);break
                continue
            assert expand_phys(W)==expand_phys(T);stats['first_steps']+=1
            L=[]
            for f in (2,1,0,None):
                l,_=directions(W,f);L.extend(l)
            L=list({primitive(t):t for t in L}.values())
            S1=set();m=[t for t in L if any(k[0]>=14 for k in t)]
            c=m+L[:9]
            if m:
                for _ in range(opt.mixed):
                    t,w=rng.choice(m),rng.choice(L);v=dict(t);coef=rng.choice((1,-1))
                    for k,y in w.items():v[k]=v.get(k,0)+coef*y
                    if any(v.values()):c.append({k:x for k,x in v.items()if x})
            for t in c:
                q=primitive(t)
                if q in S1:continue
                S1.add(q)
                if not all(coeffs(W,t)):continue
                stats['exact_second_families']+=1
                U=dense(W,t)
                C=candidates(W,U);stats['collision_parameters']+=len(C)
                for y in C:
                    QW=prepare(W,U,y)
                    if len(QW)<=18:
                        win=lift(QW,I+h)
                        print('VERIFIED',win,h,'first parameter',x,'second parameter',y,flush=True)
                        break
                if win:break
            if win:break
        if win:break
    print(h,'first directions',len(Z),dict(stats),'witness',win,flush=True)
    out.append(dict(helpers=h,directions=len(Z),stats=dict(stats)))
    if win:break
with Path(f'FMM-A955-chain-exact-helper-affine-lines-offset{opt.offset}.json').open('x')as f:
    json.dump(dict(results=out,witness=win),f,indent=2);f.write('\n')
print('TOTAL',len(out),'steps',sum(x['stats'].get('first_steps',0)for x in out),'witness',win,flush=True)
