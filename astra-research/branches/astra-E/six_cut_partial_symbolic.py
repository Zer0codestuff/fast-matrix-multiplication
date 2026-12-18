"""Exact parametric certificate for partial invariant sixth-coordinate cuts."""
from collections import Counter
from functools import lru_cache as memo
from math import prod
import json,sys
from sympy import Poly,QQ,symbols
from five_cut_symbolic import K,m,zero,one,vs,co,canonical,Cut,decode,init,cuts,mv,dot,inverse
from six_cut_symbolic import as_tuple,terminal_coords,HERE


def ix(i,d):
    a,b=divmod(i,d);assert b<5 or b==d-1
    return a,5 if b==d-1 else b


class PartialCut(Cut):
    def __init__(self,C,d,stage=6):
        self.h=stage;self.g=stage-1;axis,_,mode=C['cut'];self.coord=ix(C['original'],d)
        self.row=mode=='row';self.y=axis if self.row else (axis-1)%3
        self.colours=tuple(C['ordinary_colours']);self.r=len(self.colours)
        seed=[as_tuple(t) for t in C['pivot_tags']]
        self.p=[decode(t) for t in sorted(seed) if 'v0' not in t[1]]
        self.a=[t for t in sorted(seed) if 'v0' in t[1]]
        F=self.fixed=[ix(t,d) for t in C['fixed_col_original']]
        assert len(self.p)==len(F) and len(self.a)==self.r
        B=[(k,6) for k in self.colours];v0=[decode(q,6) for q in self.a]; v1=[decode(q,7) for q in self.a]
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
        if self.r==0:return tuple(mv(self.UI,[co(self.g,self.y,p,u,v) for p in self.p])),{},0
        def target(j):return tuple(co(self.g,self.y,decode(q,j),u,v) for q in self.a)
        known=tuple(vs(u[1],v[1]));b=max(known,default=5)+1
        tv={j:target(j) for j in (*known,b)}
        avg=[(sum((tv[j][i] for j in known),zero)+(m-len(known))*tv[b][i])/m for i in range(self.r)]
        Z=mv(self.UI,[co(self.g,self.y,p,u,v) for p in self.p]+avg)
        XX={j:tuple(z+a for z,a in zip(mv(self.DI,[a-b for a,b in zip(w,avg)]),Z[-self.r:])) for j,w in tv.items()}
        return tuple(Z[:-self.r]),XX,b

    def transform(self,z,p,u,v):
        x=co(self.g,z,p,u,v)
        if z!=self.y:return x
        a,b,c=canonical(('dummy',(),0),u,v);fixed_x,by_act,bucket=self.bridge(b,c)
        value=x-dot([self.kappa(p,q) for q in self.fixed],fixed_x)
        if self.r==0:return value
        order=list(dict.fromkeys(i for i in (u[1],v[1]) if i>=6));rename={i:j for j,i in enumerate(order,6)}
        js=vs(*p[1],u[1],v[1]);extra=max(js,default=5)+1
        def f(j):return dot([self.kappa(p,(k,j)) for k in self.colours],by_act[rename.get(j,bucket)])
        return value-sum(map(f,js),zero)-(m-len(js))*f(extra)


def certify(C,d):
    ax,_,mode=C['cut'];coord=ix(C['original'],d);G=PartialCut(C,d);cuts.append(G)
    f=symbols('m');denoms={Poly(x.denom.as_expr(),f,domain=QQ).monic() for M in (*G.blocks,G.UI,G.DI) for row in M for x in row}
    poles={r for p in denoms for r in p.ground_roots() if r.q==1 and r>=7}
    H=Counter();N=0;direct=Counter();x=(ax-1)%3 if mode=='row' else ax
    for tag,j,cnt in C['death_seed']:
        t=decode(as_tuple(tag));b=len(vs(*t[1]));u0=3 if b==3 and t[0]=='triangle_cube' else 1
        assert cnt*u0==prod(d-6-k for k in range(b)),(tag,cnt)
        for u,v in terminal_coords(t,j,ax,coord):assert not co(6,j,t,u,v),(tag,j,u,v);N+=1
        H[b]+=K(1)/u0
        if j==x:direct[b]+=K(1)/u0
    out=dict(axis=ax,coord=coord,mode=mode,verified_deaths={k:str(v) for k,v in sorted(H.items())},coefficients=N,
             direct_deaths={k:str(v) for k,v in sorted(direct.items())},
             poles=sorted(map(str,poles)),matrix_denominators=sorted(str(p.as_expr()) for p in denoms))
    (HERE/f'six-cut-partial-symbolic-certified-{ax}-{coord[0]}{coord[1]}-{mode}.json').write_text(json.dumps(out,indent=2));print(json.dumps(out,indent=2),flush=True)

if __name__=='__main__':
    d=int(sys.argv[1]) if len(sys.argv)>1 else 9;j=int(sys.argv[2]) if len(sys.argv)>2 else 0
    R=json.load(open(HERE/f'six-cut-partial-scout-d{d}.json'));C=R['results'][j];print(j,C['rank'],C['cut'],C['original'],flush=True)
    init(5);certify(C,d)
