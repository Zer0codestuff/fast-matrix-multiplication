"""Certify a new fixed-axis sixth cut via the two invariant pivot blocks."""
from collections import Counter,defaultdict
from functools import lru_cache as memo
from itertools import product
import json,sys
from pathlib import Path
import numpy as np
import five_cut_symbolic as z
from five_cut_symbolic import K,m,zero,one,vs,co,canonical
from five_cut_symbolic import Cut,decode,init,cuts,mv,dot,inverse,row_options
from five_cut_transport import get_seed,labels,symbolic,construct_prefix,cut_recipe
from six_cut_scout import split,inverse_prime,P
HERE=z.HERE


def as_tuple(x):return tuple(map(as_tuple,x)) if isinstance(x,list) else x


class GeneralCut(Cut):
    def __init__(self,here,seed,axis,coord,mode):
        self.h=here;self.g=here-1;self.coord=coord;self.row=mode=='row';self.y=axis if self.row else (axis-1)%3
        self.p=[decode(t) for t in sorted(seed) if 'v0' not in t[1]]
        self.a=[t for t in sorted(seed) if 'v0' in t[1]]
        F=self.fixed=row_options((axis+1)%3 if self.row else (axis-1)%3,5)
        assert len(self.p)==len(F) and len(self.a)==2
        B=[(k,6) for k in range(2)];v0=[decode(q,6) for q in self.a]; v1=[decode(q,7) for q in self.a]
        A=[[self.kappa(p,q) for q in F] for p in self.p]
        T=[[self.kappa(p,q) for q in B] for p in self.p]
        D=[[self.kappa(p,q) for q in F] for p in v0]
        E=[[self.kappa(p,q) for q in B] for p in v0]
        N=[[self.kappa(p,q) for q in B] for p in v1]
        u=[[*x,*(m*y for y in zz)] for x,zz in zip(A,T)]+[[*x,*(y+(m-1)*w for y,w in zip(r,s))] for x,r,s in zip(D,E,N)]
        w=[[a-b for a,b in zip(u,v)] for u,v in zip(E,N)]
        self.UI=inverse(u);self.DI=inverse(w)
        for A,B in ((u,self.UI),(w,self.DI)):
            C=list(zip(*B));assert all(dot(r,c)==int(i==j) for i,r in enumerate(A) for j,c in enumerate(C))
        self.blocks=(u,w)

    @memo(None)
    def bridge(self,u,v):
        def target(j):return tuple(co(self.g,self.y,decode(q,j),u,v) for q in self.a)
        known=tuple(vs(u[1],v[1]));b=max(known,default=5)+1
        tv={j:target(j) for j in (*known,b)}
        avg=[(sum((tv[j][i] for j in known),zero)+(m-len(known))*tv[b][i])/m for i in range(2)]
        Z=mv(self.UI,[co(self.g,self.y,p,u,v) for p in self.p]+avg)
        XX={j:tuple(z+a for z,a in zip(mv(self.DI,[a-b for a,b in zip(w,avg)]),Z[-2:])) for j,w in tv.items()}
        return tuple(Z[:-2]),XX,b


def terminal_coords(tag,j,axis,coord):
    k=(j+1)%3;a=vs(*tag[1]);p=max(a,default=5)+1
    f0=row_options(j,5);f1=row_options(k,5)
    if j==axis:f0=[u for u in f0 if u!=coord]
    if k==axis:f1=[u for u in f1 if u!=coord]
    for u in f0+[(k,i) for k in range(2) for i in (*a,p)]:
        for v in f1+[(k,i) for k in range(2) for i in (*a,p)]+([(0,p+1),(1,p+1)] if u[1]==p else []):yield u,v


def candidate(d,record):
    S,_=get_seed();C=cut_recipe(d,S);w=construct_prefix(d,C);L=labels(d);T=[symbolic(L[i],d) for i in map(int,w.ids)];tags={as_tuple(q) for q in record['pivot_tags']}
    axis,_,mode=record['cut'];orig=int(record['original']);c,f=divmod(orig,record['d']);assert f<5 or f==record['d']-1;raw=5 if f==record['d']-1 else f
    R=list(range(2*d));
    if axis==0:
        for q in C:R.pop(q['cut'][1])
    ncoord=R.index(c*d+(d-1 if raw==5 else raw));vs=[i for i,t in enumerate(T) if t in tags]
    B,alive,_,_,_=split(w,T,axis,ncoord,mode);y=axis if mode=='row' else (axis-1)%3;x=(axis-1)%3 if mode=='row' else axis
    Y=w.factors[y];Y=Y if mode=='row' else Y.transpose(0,2,1);Z=Y.reshape(w.rank,-1)%P;B=B%P
    I=inverse_prime(B[vs]);E=I@Z[vs]%P;D=(Z-B@E)%P;g=alive&np.any(D!=0,axis=1)
    out=dict(d=d,rank_mod=int(g.sum()),five_rank=w.rank,cut=[axis,ncoord,mode],original_symbolic=[c,raw],pivot_tags=sorted(tags))
    KILLS=defaultdict(Counter)
    for t,b,h in zip(T,g,alive):KILLS[t][-1 if b else y if h else x]+=1
    dead=[]
    for tag,q in sorted(KILLS.items()):
        assert len(q)==1
        fact,k=next(iter(q.items()));
        if fact>=0:dead.append((tag,fact,k))
    out['candidate_deaths']=dead
    (HERE/f'six-cut-symbolic-candidate-{axis}-{c}{raw}-{mode}.json').write_text(json.dumps(out,indent=2))
    return out


def certify(C):
    from sympy import Poly, QQ, symbols
    ax,_,mode=C['cut'];coord=tuple(C['original_symbolic']);G=GeneralCut(6,[as_tuple(q) for q in C['pivot_tags']],ax,coord,mode);cuts.append(G)
    f=symbols('m');denoms={Poly(x.denom.as_expr(),f,domain=QQ).monic() for M in (*G.blocks,G.UI,G.DI) for row in M for x in row}
    poles={r for p in denoms for r in p.ground_roots() if r.q==1 and r>=7}
    H=Counter();N=0
    for tag,j,cnt in C['candidate_deaths']:
        t=decode(as_tuple(tag));b=len(vs(*t[1]));d=3 if b==3 and t[0]=='triangle_cube' else 1
        assert cnt*d==int(np.prod([C['d']-6-k for k in range(b)])),(tag,cnt)
        for u,v in terminal_coords(t,j,ax,coord):assert not co(6,j,t,u,v),(tag,j,u,v);N+=1
        H[b]+=K(1)/d
    out=dict(axis=ax,coord=coord,mode=mode,verified_deaths={k:str(v) for k,v in sorted(H.items())},coefficients=N,
             poles=sorted(map(str,poles)),matrix_denominators=sorted(str(p.as_expr()) for p in denoms))
    (HERE/f'six-cut-symbolic-certified-{ax}-{coord[0]}{coord[1]}-{mode}.json').write_text(json.dumps(out,indent=2));print(json.dumps(out,indent=2),flush=True)

if __name__=='__main__':
    j=int(sys.argv[1]) if len(sys.argv)>1 else 0
    R=json.load(open(HERE/'six-cut-scout-d9.json'));PICK=R['results'][j];PICK['d']=R['d']
    C=candidate(13,PICK);print('candidate rank',C['rank_mod'],'deaths',len(C['candidate_deaths']),flush=True)
    init(5);certify(C)
