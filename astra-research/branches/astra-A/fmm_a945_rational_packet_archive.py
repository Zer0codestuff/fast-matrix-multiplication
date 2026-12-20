"""Constructive exact-Q local trade walk seeded by fixed-pair atlas exchanges."""
import argparse,collections,glob,itertools,json,math,random,sys,time
from pathlib import Path
from fractions import Fraction as Q
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--visits',type=int,default=10000)
p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=20);opt=p.parse_args()
deadline=time.monotonic()+opt.seconds
S=Path('fmm_a878_mixed_axis_rational_flip_walk.py').read_text()
sys.argv=sys.argv[:1];exec(S[:S.index('seeds=[N]')],globals())
O=json.load(open(N));base=load(N)
IC=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
F=json.load(open('FMM-A930-rational-widthfive-exact-batch.json'))['open']
H={tuple(z['helpers'])for z in json.load(open('FMM-A928-widthfive-rational-batch-horn.json'))['result']['horn_closed']}
H|={tuple(z['helpers'])for z in json.load(open('FMM-A935-widthfive-fast-horn.json'))if z['closed']}
M={tuple(z['helpers'])for f in glob.glob('FMM-A932-widthfive-retraction-replay-offset*.json')for z in json.load(open(f))}
D={tuple(z['helpers'])for z in json.load(open('FMM-A933-primitive-helper-packets-and-direct-sums.json'))['results']if z['combined_closed']}
R=Path('FMM-A937-widthfive-general-marked-spaces-q3-corrected.json')
if R.exists(): H|={tuple(z['helpers'])for z in json.loads(R.read_text())if z['evidence']}
P=sorted((z['helpers']for z in F if tuple(z['helpers'])not in H|M|D),key=tuple)[opt.offset:opt.offset+opt.limit]
def prim(t):
    Z=[norm(v)for v in t];return tuple([v for v,c in Z]+[math.prod(c for v,c in Z)])
def compact(T,J,P):
    U=[]
    for t in T:
        w=prim([tuple(t[k][j]for j in P[k])for k in range(3)])
        U.append(tuple(list(w[:3])+[w[3]*t[3]]))
    return merge(U)
atl=[]
for d in range(3):
    f=json.load(open(f'FMM-A876-complete-rational-dyad-atlas-free{d}.json'))
    G=[]
    for F0 in f['families']:
        for (u,v),R0 in zip(itertools.product(F0['u_basis'],F0['v_basis']),F0['generators']):
            if len(R0)>1:
                G.append((u,v,tuple((i,Q(x))for i,x in R0),{i for i,x in R0}))
    atl.append(G)
raw=[]
for J in P:
    I=IC+J;K=set(I)
    maps=[];piv=[]
    for k in 'uvw':
        P0=sp.Matrix([O[k][i]for i in I]).T
        C=sp.Matrix.hstack(*P0.columnspace());J0=list(C.T.rref()[1]);piv.append(J0)
        maps.append([[Q(str(x))for x in r]for r in (C*C[J0,:].inv()).tolist()])
    B=compact([base[i]for i in I],I,piv);local=expand(B)
    seeds=[B]
    for ax,G in enumerate(atl):
        for u,v,coef,supp in G:
            if not supp<=K:continue
            R=[k for k in range(3)if k!=ax]
            for ii,z in coef[:2]:
                W=[[tuple(Q(x)for x in O[k][i])for k in 'uvw']for i in I];S0=W[I.index(ii)][ax]
                W[I.index(ii)][R[0]]=tuple(map(Q,u));W[I.index(ii)][R[1]]=tuple(map(Q,v))
                for i,c in coef:
                    a0=W[I.index(i)]
                    if i==ii:a0[ax]=tuple(y/z for y in S0)
                    else:a0[ax]=tuple(x-c*y/z for x,y in zip(a0[ax],S0))
                T0=compact([prim(w)for w in W],I,piv)
                assert expand(T0)==local
                seeds.append(T0)
    print(J,'verified local seeds',len(set(tuple(sorted(t))for t in seeds)),flush=True)
    raw.append(dict(helpers=J,slots=I,maps=maps,local=local,pool=seeds[:45],
                    signs=collections.Counter(),visits=0,near=-1))
def plus(T):
    i,j=rng.sample(range(len(T)),2);k=rng.randrange(3)
    v=T[j][k]
    if v==T[i][k]:return
    s=rng.choice([Q(-1),Q(1),Q(1,2),Q(2)])
    a,b=list(T[i]),list(T[i]);a[k],x=linear(a[k],v,s)
    if not x:return
    a[3]*=x;b[k]=v;b[3]*=-s
    W=list(T);W[i]=tuple(a);W.append(tuple(b))
    return move(W,k,len(W)-1,j,rng.choice([Q(1),Q(-1),Q(1,2),Q(2)]))
def lift(W,maps):
    out=[]
    for t in W:
        V=[tuple(sum(m[j]*y for j,y in enumerate(t[k]))for m in maps[k])for k in range(3)]
        z=prim(V);out.append(tuple(list(z[:3])+[z[3]*t[3]]))
    return out
found=None;visited=0
while visited<opt.visits and time.monotonic()<deadline and raw:
    R=rng.choice(raw);P=R['pool'];T=rng.choice(P);n=len(R['slots']);G=groups(T)
    L=pairs(T,G)
    if (not L or rng.random()<.30)and len(T)<n+2:
        W=plus(T)
        if W is None:continue
    elif L:
        k,i,j=rng.choice(L)
        if rng.random()<.5:i,j=j,i
        u,v=[l for l in range(3)if l!=k]
        U,V=T[i],T[j];s=U[3]/V[3]
        H=[]
        if rng.random()<.45:H=list(hits(U[u],V[u],G[u]))+[-x/s for x in hits(V[v],U[v],G[v])]
        H.extend([Q(1),Q(-1),Q(2),Q(-2),Q(1,2),Q(-1,2)])
        x=rng.choice(H)
        if max(x.numerator.bit_length(),x.denominator.bit_length())>24:continue
        W=move(T,k,i,j,x)
    else:continue
    visited+=1;R['visits']+=1
    if len(W)<n:
        assert expand(W)==R['local'];K=set(R['slots'])
        T=[t for j,t in enumerate(base)if j not in K]+lift(W,R['maps'])
        assert expand(T)==truth
        found=f'FMM-A945-rational-779-rank{len(T)}.json';dump(T,found)
        print('VERIFIED',found,R['helpers'],flush=True);break
    R['signs'][len(W)]+=1
    if len(W)<=n+2 and (len(P)<130 or rng.random()<.20):
        if len(P)>=130:P.pop(rng.randrange(10,len(P)))
        P.append(W)
out=[dict(helpers=z['helpers'],visits=z['visits'],seen_sizes=dict(z['signs']))for z in raw]
with Path(f'FMM-A945-rational-packet-archive-run-offset{opt.offset}.json').open('x')as file:
    json.dump(dict(results=out,witness=found,visited=visited),file,indent=2);file.write('\n')
archives=[]
for R in raw:
    pool=sorted(set(tuple(sorted(t))for t in R['pool']),key=lambda t:(len(t),sum(sum(abs(q)for q in v)for x in t for v in x[:3])))
    verified=[]
    for T in pool[:96]:
        assert expand(T)==R['local']
        verified.append([[[str(y) for y in v]for v in x[:3]]+[str(x[3])]for x in T])
    archives.append(dict(helpers=R['helpers'],slots=R['slots'],verified=verified,
                         maps=[[[str(x) for x in v]for v in W]for W in R['maps']]))
with Path(f'FMM-A945-rational-packet-archive-offset{opt.offset}.json').open('x')as file:
    json.dump(archives,file,separators=(',',':'));file.write('\n')
print('TOTAL exact moves',visited,'witness',found,'archived',sum(len(r['verified'])for r in archives),flush=True)
