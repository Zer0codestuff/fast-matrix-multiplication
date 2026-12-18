"""Find whole two-name proportionality orbits obtainable by another free C fill."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
import os,sys,json
from scout_E28_with_B_oblique_crop import B,HERE,circuit,apply,section,norm0
from complete_fmm_crop import rows
from finite_e20_d13_orbit_kernel import marked,axes
from solve_B1_quadratic_orbit_completion import System
from scout_B1_higher_orbit_completion import basis,reduce


def pairclass(t,u,d):
    def reps(z):
        k,V,s=z
        return [(k,V[i:]+V[:i],s) for i in range(len(V))] if k=='triangle_cube' else [z]
    def one(z,w):
        X={}
        return tuple((k,tuple(v if v<5 or v>=d-1 else X.setdefault(v,5+len(X)) for v in U),s) for k,U,s in (z,w))
    return min(one(z,w) for z,w in product(reps(t),reps(u)))

def run(d=19):
    start=perf_counter();D=json.load(open(B/'CROP-COMPLETION-E20-d19-COORDINATES.json'));P=json.load(open(B/'E20-COMPLETION-STRUCTURE-d19.json'));cwd=Path.cwd();os.chdir(B)
    try:ra=circuit(d,variant='e20',meta=True)
    finally:os.chdir(cwd)
    s,T,O,W,sy,fr,tags=ra;a,b,c=s;G={t:i for i,t in enumerate(tags)};Cr=rows(T[2]);sec=section(ra,D);F0=[rows(t) for t in sec[1]];X=[{u:i for i,u in enumerate(U)} for U in axes(d)];X[0].pop((0,0));X[0]={u:i for i,u in enumerate(sorted(X[0],key=X[0].get))}
    def i(t):return G[t[0],tuple(t[1]),t[2]]
    @memo(None)
    def lr(i0):return {j//a:x for j,x in Cr(O[2][i0]).items() if j%a==0}
    @memo(None)
    def C(i0):return F0[2](sec[2][2][i0])
    @memo(None)
    def deg(i0):return len({a for a in tags[i0][1] if 5<=a<d-1})
    J=defaultdict(list);K=defaultdict(list);P0=[lr(i(t)) for t in P['protected_basis']];H,I=basis(P0);old=System()
    for t in P['protected_basis']:assert old.add(lr(i(t)),{},i(t))[0]>0
    rr=[F0[j] for j in (0,1)]
    @memo(32768)
    def canonical(j,t):return norm0(rr[j](t))
    @memo(None)
    def free(i0):return bool(reduce(H,lr(i0)))
    for i0,t in enumerate(tags):
        T0=[canonical(j,sec[2][j][i0]) for j in (0,1)]
        if not (T0[0] and T0[1]):continue
        for j,k in enumerate(T0):J[j,k].append(i0)
    for (j,T0),V in J.items():
        if len(V)<2:continue
        for x,y in combinations(V,2):
            if max(deg(x),deg(y))<2 or not (free(x) or free(y)):continue
            k0=pairclass(tags[x],tags[y],d);k1=pairclass(tags[y],tags[x],d)
            if k0<=k1:K[j,k0].append((x,y))
            else:K[j,k1].append((y,x))
    print('candidate pair orbits',len(K),'total member counts',Counter(len(v) for v in K.values()),'sec',round(perf_counter()-start,1),flush=True)
    out=[];hits=[]
    for k,L in sorted(K.items()):
        j,t=k;L=list(dict.fromkeys(L));x,y=L[0];U,V=C(x),C(y);p,q=lr(x),lr(y)
        # ±small ratios heuristic (full compatibility verified at each accepted ratio).
        R={F(v,u) for v,u in product(range(-4,5),range(1,5)) if v}
        if U and V:
            h=min(set(U)&set(V),default=None)
            if h is not None:R.add(U[h]/V[h])
        ok=[];first=None
        for ratio in sorted(R):
            Z=old.copy();bad=None
            for a0,b0 in L:
                x0=apply(lr(b0),-ratio,dict(lr(a0)));y0=apply(C(b0),ratio,apply(C(a0),-1));
                k0,e=Z.add(x0,y0,(a0,b0))
                if k0<0:bad=e;break
            if bad is None:
                for t0 in P['kill_selected']:Z.add(lr(i(t0)),{},i(t0))
                Y=Z.solution(c);dead=0;plus=0
                def change(i):
                    e=dict(C(i))
                    for h,v in lr(i).items():apply(Y[h],v,e)
                    return e
                for a0,b0 in L:
                    P1,P2=change(a0),change(b0);assert P1==apply(P2,ratio);plus+=bool(P1);dead+=not P1
                lost=sum(bool(change(i(t0))) for t0 in P['kill_selected']);H0=dict(ratio=str(ratio),preserved_B_selected=len(P['kill_selected'])-lost,live_merges=plus,zero_pair_count=dead,
                    delta=[[(i,str(r)) for i,r in sorted(p.items())] for p in Y]);ok.append(H0);hits.append((t,H0));
            elif first is None:first=bad
        d0=dict(unchanged_leg=j,pair_template=t,orbit_size=len(L),successful=ok,first_obstruction=first);out.append(d0)
        print(j,t,len(L),[(a['ratio'],a['preserved_B_selected'],a['live_merges'],a['zero_pair_count']) for a in ok],'sec',round(perf_counter()-start,1),flush=True)
    (HERE/f'E20-B1-quadratic-merge-orbits-d{d}.json').write_text(json.dumps(dict(d=d,distinct_orbits=len(K),results=out),indent=2)+'\n')
if __name__=='__main__':run()
