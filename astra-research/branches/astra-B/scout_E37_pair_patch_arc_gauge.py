"""Share real/anchored arc updates on E37's exact rank-one pair pivots."""
from collections import Counter,defaultdict
from fractions import Fraction as F
import json,sys
from pathlib import Path
from compile_E37_odd_shear import scrape
from compile_E35_odd_steiner import raw_module,trace,drops,HERE

def tag(x):return x[0],tuple(x[1]),x[2]

def arcs(t):
    k,V,b=t;i,j,l=V;c=3*b;a=2-b;h=1+b
    if k=='cube':return ((c,i,j,1),(c,j,l,1),(c,l,i,1))
    return ((a,j,l,1),(h,l,i,1),(c,i,j,-1))

def run(path):
    R=json.loads(path.read_text());n=R['N'];d=n//2;S,P,T0,B=scrape(n,(0,1));M=raw_module(n,False);piv=[tag(t) for t in R['pivot_tags']]
    tags=[q for f,L in trace(M,d) for q in L if q in T0 and q not in B and q not in piv];assert len(tags)==R['rank']
    Z={(tag(t),tag(p)):F(c) for t,D in R['coefficients_by_tag'] for p,c in D}
    signs=defaultdict(dict);F0={}
    for t in tags:
        if t[0] not in ('tri','cube'):continue
        F0[t]=arcs(t)
        for c,i,j,s in F0[t]:signs[c,i,j][t]=s
    out=[]
    for p in piv:
        v0={t:w for (t,u),w in Z.items() if u==p};W={t:x for t,x in v0.items() if t in F0};base=len(W);C={};frequency=[]
        while W:
            G=defaultdict(Counter)
            for T,w in W.items():
                for c,i,j,s in F0[T]:G[c,i,j][w*s]+=1
            # Use caches even if some touched forms need an opposing residual.
            # Score real/arithmetic changes, not merely number of matches.
            cand=[]
            for u,rows in G.items():
                for q,qc in rows.items():
                    added=sum(t not in W for t in signs[u]);gain=qc-added-1
                    if gain>0:cand.append((gain,qc,-added,-F(abs(q)),u,q))
            if not cand:break
            gain,qc,neg,u0,u,q=max(cand);C[u]=C.get(u,F(0))+q;frequency.append((u,str(q),qc,-neg,gain));
            for t,s in signs[u].items():
                z=W.get(t,F(0))-s*q
                if z:W[t]=z
                else:W.pop(t,None)
        independently={t:v0.get(t,F(0))-sum(s*C.get((c,i,j),F(0)) for c,i,j,s in F0[t]) for t in F0};assert {t:q for t,q in independently.items() if q}==W
        q=dict(pivot=p,old_triangle_corrections=base,new_triangle_corrections=len(W),cached_arc_updates=[(t,str(w)) for t,w in C.items() if w],choices=frequency,
               native_nontriangle_corrections=len(v0)-base,estimated_triangle_add_saving=base-len(W)-len(C))
        out.append(q);print(q,flush=True)
    W=dict(source=path.name,n=n,scope='Arc-gauge hits inside triangle/cube subfamily; separate direct residual necessary for every other term; assumes no effect on row/column offset caches.',results=out,
           nominal_triangle_add_saving=sum(q['estimated_triangle_add_saving'] for q in out))
    (HERE/f'E37-ODD-PAIR-PATCH-ARC-SCOUT-n{n}-k{len(piv)}.json').write_text(json.dumps(W,indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]))
