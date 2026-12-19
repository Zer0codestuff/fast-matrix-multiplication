"""Optimize the last two independent row freedoms after the E51 reverse-π prefix."""
from fractions import Fraction as F
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
from bisect import bisect_left
import gzip,json,sys,time
from merge_weighted_pairs_exact import load,read,normalize
from solve_B1_quadratic_orbit_completion import System
from scout_E28_with_B_oblique_crop import apply
from E51_single_defect_A_ghost import full_portfolio
p=Path(__file__).resolve().parent
def run(path,S):
 start=time.perf_counter();tags0=json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'));tags=[(k,tuple(v),r)for k,v,r in tags0]
 with gzip.open(path,'rt')as f:
    h,n=load(f);T=list(map(read,f));assert len(T)==n==len(tags)
 a,b,c=h;d=a//2;assert a==b-1==c-1
 cut=tuple(d+x for x in S);idx={v:i for i,v in enumerate(cut)};A=(a-len(cut));nf=A*b;ng=len(cut)*b
 idx_tag={t:i for i,t in enumerate(tags)};raw=[]
 def split(V):
    R=defaultdict(F);G={}
    for i,w in V:
        u,v=divmod(i,b)
        if u in idx:G[idx[u]*b+v]=F(w);u=d
        R[(u-bisect_left(cut,u))*b+v]+=w
    return dict(G),{i:w for i,w in R.items()if w}
 cutset=set(cut);active=[]
 for i,(w,V)in enumerate(T):
    if any((u%a)not in cutset for u,_ in V[2]):active.append(i)
    raw.append(split(V[0]))
 pivot,secondary=full_portfolio(d,S,True,True)
 tail=[t for h in S for t in (next(t for t in pivot if t[0]=='cube'and d in t[1]and h in t[1]),('column',(h,0),2))]
 head=[t for t in pivot if t not in tail];pos={idx_tag[t]:j for j,t in enumerate(tail)}
 W=System()
 for t in head+tail:
    i=idx_tag[t];g,f=raw[i];E={h:-v for h,v in f.items()}
    if i in pos:E[nf+pos[i]]=F(1)
    assert W.add(g,E,i)[0]==1
 assert len(W.R)==ng
 Z=W.solution(ng)
 # Selected-only cubic pivots are not allowed alternative row pivots.
 cubes={('tri',tuple(S[i]for i in I),r)for I in product(range(len(S)),repeat=3)if len(set(I))==3 for r in (0,1)}
 C={}
 for i in active:
    g,f0=raw[i]
    if not g:continue
    V=dict(f0)
    for k,c0 in g.items():apply(Z[k],c0,V)
    f={j:v for j,v in V.items() if j<nf};z={j-nf:v for j,v in V.items()if j>=nf}
    C[i]=z,f
 for i in active:
    t=tags[i]
    if t in set(head)|secondary or i in pos:
       assert i in C and C[i]==({pos[i]:1}, {})if i in pos else C.get(i,({},{ }))==({},{})
 baseline_dead={i for i,(g,f)in C.items()if not f};M=[]
 for rh,h0 in enumerate(S):
    eligible=[i for i,(g,f)in C.items()if g and all(j//2==rh for j in g)and tags[i]not in cubes]
    eligible_scored=[i for i,(g,f)in C.items()if g and all(j//2==rh for j in g)]
    best=None
    for i,j in combinations(eligible,2):
        Q,H=C[i];R,K=C[j];a0,b0=(Q.get(2*rh+s,0)for s in (0,1));c0,d0=(R.get(2*rh+s,0)for s in (0,1));den=a0*d0-b0*c0
        if not den:continue
        L={}
        for i0,x,y in [(0,-d0,b0),(1,c0,-a0)]:
            F0={q:x*z/den for q,z in H.items()}if x else{}
            if y:apply(K,F(y,den),F0)
            L[i0]=F0
        U=[]
        for i0 in eligible_scored:
            g,f=C[i0];Q0=dict(f)
            for s,z in g.items():apply(L[s%2],z,Q0)
            if not Q0:U.append(i0)
        if best is None or len(U)>best[0]:best=(len(U),i,j,U,L)
    n0,i,j,U,L=best
    extra=set(U)-baseline_dead;gone=(baseline_dead&set(eligible_scored))-set(U)
    print('row',h0,'menus',len(eligible),'best','net',len(extra)-len(gone),'pivots',tags[i],tags[j],'gains',*[tags[i]for i in sorted(extra)],flush=True)
    M.append(dict(h=h0,eligible=len(eligible),choice=[tags[i],tags[j]],extra=[tags[i]for i in sorted(extra)],gone=[tags[i]for i in sorted(gone)],L=L))
 H={}
 for j,F0 in enumerate(M):
    for k,v in F0['L'].items():H[2*j+k]=v
 total=[]
 for i,(g,f)in C.items():
    V=dict(f)
    for j,c0 in g.items():apply(H[j],c0,V)
    if not V:total.append(i)
 net=len(total)-len(baseline_dead)
 I=dict(N=b,d=d,cuts=S,free_count=len(tail),baseline_dead=len(baseline_dead),new_dead=len(total),net=net,new_tags=[tags[i]for i in sorted(set(total)-baseline_dead)],lost_tags=[tags[i]for i in sorted(baseline_dead-set(total))],menus=[{k:v for k,v in Q.items()if k!='L'}for Q in M],seconds=time.perf_counter()-start)
 (p/f'E54-E51-final-row-portfolio-n{b}-k{len(S)}.json').write_text(json.dumps(I,indent=2)+'\n');print({k:v for k,v in I.items()if k!='menus'},flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
