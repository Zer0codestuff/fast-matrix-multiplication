"""Follow separated rebases through the genuinely new six-helper seeds."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--walk',type=int,default=200)
p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=8);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a962_joint_same_axis_group_contacts.py').read_text();exec(s[s.index("s=Path('fmm_a951"):s.index('E=json.load')])
raw=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text()
exec(raw[raw.index('def expand('):raw.index('def compact(')].replace('def expand(', 'def expand_phys('))
s=Path('fmm_a993_widthsix_joined_affine_deformations.py').read_text();exec(s[s.index('def lift20('):s.index('def iprim(')])
E=[z for f in glob.glob('FMM-A993-widthsix-affine-deformations-offset*.json')for z in json.load(open(f))['results']if z['seed']]
out=[];win=None
for e in E[:a.limit]:
    if time.monotonic()>deadline:break
    W=json.load(open(e['seed']));S=I+e['helpers'];J0=[list(sp.Matrix([F[k][i]for i in S]).rref()[1])for k in 'uvw']
    Z=[tuple(tuple(Q(W[k][i][j])for j in J)for k,J in zip('uvw',J0))for i in range(293,313)]
    bench=expand_phys(compact(S));assert expand_phys(Z)==bench
    T0=tuple(prim(t)for t in Z);Y=expand(T0)
    pool=[T0];seen=set();counts=collections.Counter();best=None;alive=[]
    def test(T,route):
        if len(T)<20:
            assert expand(T)==Y
            return lift20(T,S,'group-path-'+route+'-'+str(len(out)))
    def score(T):
        h=[sum(len(V)*(len(V)-1)//2 for V in B.values())for B in
           [{t[k]:[1 for w in T if w[k]==t[k]]for t in T}for k in range(3)]]
        return sum(h),min(h)
    while pool and counts['states']<a.walk and time.monotonic()<deadline:
        T=pool.pop(0);key=tuple(sorted(T))
        if key in seen:continue
        seen.add(key);counts['states']+=1
        G=groups0(T);K=[]
        for g in G:
            if len(g.I)>g.A.cols:
                win=test(join(T,g.material(g.M),g.I),'group-rank');break
            for i,t in enumerate(T):
                if i in g.I:continue
                U={a:vec(t[a])for a in g.p}
                r=g.both(U)
                if r:
                    Z=join(T,r,g.I);win=test(Z,'direct-contact')
                    if win:break
                    K.append(Z)
                for k,v in U.items():
                    r=g.one(k,v)
                    if r:
                        counts['external-exposures']+=1
                        Z=join(T,r,g.I);win=test(Z,'via-one-factor')
                        if win:break
                        K.append(Z)
                if win:break
            if win:break
            for k in g.p:
                B=g.maps[k]
                for i,j in itertools.combinations(range(B.cols),2):
                    for z in (-1,1):
                        Z=g.one(k,B[:,i]+z*B[:,j])
                        if Z:K.append(join(T,Z,g.I))
            for h in G:
                if h==g or g.I&h.I:continue
                for k in set(g.p)&set(h.p):
                    L=inter(g.maps[k],h.maps[k])
                    for r in L:
                        A=g.one(k,r);B=h.one(k,r)
                        if A and B:
                            counts['shared-chart-exposures']+=1
                            Z=join(T,A+B,g.I|h.I)
                            win=test(Z,'shared-exposure')
                            if win:break
                            K.append(Z)
                    if win:break
                if win:break
            if win:break
        if win:break
        Z=mix(T,G)
        if Z is not None:
            win=test(Z,'matched-groups')
            if win:break
        C=[z for z in K if tuple(sorted(z))not in seen]
        rng.shuffle(C);C=sorted(C,key=score,reverse=True)
        for z in C[:4]:
            # Keep all witnesses exact, even if a future walk mutates its state bank.
            assert expand(z)==Y
            pool.append(z)
        if len(pool)>64:pool=pool[:48]+rng.sample(pool[48:],16)
    print(e['helpers'],dict(counts),win,flush=True)
    out.append(dict(helpers=e['helpers'],seed=e['seed'],counts=dict(counts),witness=win))
    if win:break
with Path(f'FMM-A1008-widthsix-contact-paths-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),'witness',win,flush=True)
