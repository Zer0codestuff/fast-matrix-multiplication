"""Independent sum block audit of the two stronger sixth cuts, and E12/C17 compatibility."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from functools import lru_cache as memo
from collections import Counter
import json,math
import sympy as sp
from audit_E_sum_bridge import Cut,S,T,E,D
def tagify(tag):return (tag[0],tuple(tag[1]),tuple(tag[2]))
def xform(i,d):
    a,b=divmod(i,d);assert b<5 or b==d-1
    return a,5 if b==d-1 else b
class Partial(Cut):
    def __init__(self,C,d):
        self.h=6;self.g=5
        ax,_,mode=C['cut'];self.coord=xform(C['original'],d)
        self.row=mode=='row';self.y=ax if self.row else (ax-1)%3
        self.colours=tuple(C['ordinary_colours']);self.r=len(self.colours)
        seed=[tagify(q) for q in C['pivot_tags']]
        self.p=[S.decode(g) for g in sorted(seed) if 'v0' not in g[1]]
        self.a=[g for g in sorted(seed) if 'v0' in g[1]]
        F=self.fixed=[xform(j,d) for j in C['fixed_col_original']]
        assert (len(self.p),len(self.a))==(len(F),self.r)
        O=[(k,6) for k in self.colours]
        v0=[S.decode(t,6) for t in self.a];v1=[S.decode(t,7) for t in self.a]
        A=[[self.kappa(p,q) for q in F] for p in self.p]
        T=[[self.kappa(p,q) for q in O] for p in self.p]
        D=self.D=[[self.kappa(p,q) for q in F] for p in v0]
        E=[[self.kappa(p,q) for q in O] for p in v0]
        N=self.N=[[self.kappa(p,q) for q in O] for p in v1]
        m=S.m
        U=[[*row,*col] for row,col in zip(A,T,strict=True)]+[
            [*(m*v for v in Dr),*(a+(m-1)*b for a,b in zip(Er,Nr,strict=True))]
            for Dr,Er,Nr in zip(D,E,N,strict=True)]
        W=[[a-b for a,b in zip(Er,Nr)] for Er,Nr in zip(E,N)]
        self.blocks=U,W
        self.SI=S.inverse(U);self.DI=S.inverse(W)
    @memo(None)
    def bridge(self,u,v):
        b=max(S.vs(u[1],v[1]),default=5)+1
        if not self.r:return tuple(S.mv(self.SI,[S.co(self.g,self.y,p,u,v) for p in self.p])),{},b
        known=tuple(S.vs(u[1],v[1]))
        Y={j:tuple(S.co(self.g,self.y,S.decode(q,j),u,v) for q in self.a) for j in (*known,b)}
        total=[sum((Y[j][i] for j in known),S.zero)+(S.m-len(known))*Y[b][i] for i in range(self.r)]
        Z=S.mv(self.SI,[S.co(self.g,self.y,p,u,v) for p in self.p]+total);k=len(self.p)
        c=[u+v for u,v in zip(S.mv(self.D,Z[:k]),S.mv(self.N,Z[k:]),strict=True)]
        x={j:tuple(S.mv(self.DI,[a-b for a,b in zip(w,c,strict=True)])) for j,w in Y.items()}
        return tuple(Z[:k]),x,b
    def transform(self,z,p,u,v):
        x=S.co(self.g,z,p,u,v)
        if z!=self.y:return x
        _,b,c=S.canonical(('dummy',(),0),u,v)
        fixed_x,by_act,bucket=self.bridge(b,c)
        y=x-S.dot([self.kappa(p,q) for q in self.fixed],fixed_x)
        if not self.r:return y
        order=list(dict.fromkeys(i for i in (u[1],v[1]) if i>=6));rename={i:j for j,i in enumerate(order,6)}
        js=S.vs(*p[1],u[1],v[1]);extra=max(js,default=5)+1
        def f(j):return S.dot([self.kappa(p,(k,j)) for k in self.colours],by_act[rename.get(j,bucket)])
        return y-sum(map(f,js),S.zero)-(S.m-len(js))*f(extra)
def types_for(t,j,axis,coord):
    vr=[x for x in t[1] if x>=6]
    def co(ax):
        ext=set(S.row_options(ax,5));ext|=set(product(range(2), range(6,13)))
        if ax==axis:ext.discard(coord)
        return ext
    def canon(xs):
        a={}
        return tuple((b,j if j<6 or j in vr else a.setdefault(j,6+len(vr)+len(a))) for b,j in xs)
    return {canon(pair) for pair in product(co(j),co((j+1)%3))}
def check_inverse(B,i):
    den=set();z=sp.Symbol('m')
    for Q,R in ((B,i),(i,B)):
        r=len(Q)
        assert all(S.dot(Q[x],[R[h][y] for h in range(r)])==int(x==y) for x,y in product(range(r),repeat=2))
    for L in B+i:
        for x in L:
            f=sp.Poly(x.denom.as_expr(),z,domain=sp.QQ).monic().as_expr()
            assert not any(a.is_Integer and a>=0 for a in sp.ground_roots(f,z))
            den.add(str(f))
    return sorted(den)

def run(index):
    global_c=json.load(open(E/'six-cut-partial-scout-d9.json'));d=global_c['d'];C=global_c['results'][index]
    B=Partial(C,d);S.cuts.append(B)
    axis,coord=C['cut'][0],B.coord
    invs=[check_inverse(A,X) for A,X in zip(B.blocks,(B.SI,B.DI),strict=True)]
    prior={tagify(tag) for e in json.load(open(E/'five-cut-death-seed.json'))['stages'] for tag,_,_ in e}
    deaths={};cnt=Counter();checked=0
    N=Counter(T.symbolic(t,d) for t in T.labels(d))
    for tag,i,k in C['death_seed']:
        t=S.decode(tagify(tag));j=len(S.vs(*t[1]));assert j in (0,1)
        assert j in (0,1) and tagify(tag) not in prior and t not in deaths
        assert N[tagify(tag)]==k==math.prod(d-6-x for x in range(j))
        pat=types_for(t,i,axis,coord)
        assert all(S.co(6,i,t,u,v)==0 for u,v in pat)
        cnt[j]+=1;deaths[t]=i;checked+=len(pat)
    E12=json.load(open(E/'five-cut-symbolic-relations.json'))
    Drops=json.load(open(E/'five-cut-relations-m9.json'))['relations']
    all_updated=[];all_drops=[]
    for p in E12:
        if 'merge' in p:
            a,b=(tuple((t[0],tuple(t[1]),t[2])) for t in p['merge']);all_drops.append(a);all_updated.append((b,1))
        else:
            all_drops.extend(S.decode(tagify(q)) for q in Drops[p['stage']]['drop_symbols'])
            all_updated.extend(((t[0],tuple(t[1]),t[2]),p['factor']) for t,x in p['relation'] if x not in ('0','0/1'))
    may_resurrect=[t for t,i in all_updated if deaths.get(t)==i]
    overlap=[t for t in all_drops if t in deaths]
    nonzero_E12_pivots=[]
    for step in E12:
        if 'merge' in step:continue
        i=step['factor'];t=(step['pivot'][0],tuple(step['pivot'][1]),step['pivot'][2])
        bad=[(u,v,str(w)) for u,v in types_for(t,i,axis,coord) if (w:=S.co(6,i,t,u,v))]
        nonzero_E12_pivots.append((step['stage'],i,len(bad),bad[:1]))
    K={z:('boundary',(2,),z) for z in [0,14,15,16,23]}
    T0=[(2,{14:1,16:-1}),(2,{15:1,23:-1}),(2,{14:1,15:-1,0:-1}),
        (1,{14:1,16:-1,0:-1}),(0,{14:1,16:2,15:1,23:1})]
    for i,c in T0:
        assert all(not sum((S.co(6,i,K[k],u,v)*a for k,a in c.items()),S.zero) for u,v in types_for(K[0],i,axis,coord))
    old={j:deaths[t] for j,t in K.items() if t in deaths}
    assert not any(t in K.values() for t,i in all_updated);assert not set(K.values())&set(all_drops)
    out=dict(index=index,axis=axis,coord=coord,denominators=invs,cut_deaths=dict(cnt),checked=checked,
        E12_possible_resurrection=may_resurrect,E12_death_overlap=overlap,nonzero_raw_E12_pivots=nonzero_E12_pivots,
        C17_relations_zero=True,cut_deaths_in_C17=old,new_C17_zero_from_Z=(old.get(0)==2))
    S.cuts.pop();S.raw.cache_clear()
    return out
if __name__=='__main__':
    seeds,_=S.get_seed();[S.cuts.append(Cut(i,seed)) for i,seed in enumerate(seeds,1)]
    out=[]
    for r in (0,4):out.append(run(r));print(out[-1],flush=True)
    (D/'audit_E_partial_C17_result.json').write_text(json.dumps(out,indent=2)+'\n')
