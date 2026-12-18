"""Exact sparse uniform two-leg C26 completions, no writes outside branch B."""
from itertools import product
from functools import lru_cache
from pathlib import Path
import json,sys,time
C=Path('../astra-C').resolve()
sys.path.insert(0,str(C))
import C22_symbolic_six as c
from e12_symbolic_fill_budget import tally
z=c.z

def scan(J):
    M=J.mask;ax=J.axis
    fixed=[(a,i) for a,i in product(range(2),range(6))]
    cut={(a,k) for a,k in product(range(2),(0,2,3))};R=[x for x in fixed if x not in cut]
    fr,fc=(R,fixed) if ax==0 else (fixed,R)
    idx={q:i for i,q in enumerate(J.F)};idx2={q:i for i,q in enumerate(J.B)}
    @lru_cache(None)
    def get(out,u,v):
        A,B,p=J.bridge(u,v);r,(k,i)=out
        return -A[idx[out]] if i<6 else -B.get(i,B[p])[idx2[r,(k,6)]]
    def global0(out,moving=False):
        j=7 if moving else 6
        V={('ff',u,v):get(out,u,v) for u,v in product(fr,fc)}
        for u,b in product(fr,range(2)):V['fo',u,b]=get(out,u,(b,j))
        for a,v in product(range(2),fc):V['of',a,v]=get(out,(a,j),v)
        for a,b in product(range(2),repeat=2):
            V['diag',a,b]=get(out,(a,j),(b,j));V['off',a,b]=get(out,(a,j),(b,j+1))
        return {k:q for k,q in V.items() if q}
    GG=[global0(q) for q in J.F];L=[]
    for j,u in enumerate(J.B):
        G=global0(u,True);gg={}
        for f,b in product(fr,range(2)):gg['x',f,(b,6)]=get(u,f,(b,6))-get(u,f,(b,7))
        for b,f in product(range(2),fc):gg['x',(b,6),f]=get(u,(b,6),f)-get(u,(b,7),f)
        for a,b in product(range(2),repeat=2):
            q=get(u,(a,7),(b,8));r=get(u,(a,6),(b,7));s=get(u,(a,7),(b,6));h=get(u,(a,7),(b,7));k=get(u,(a,6),(b,6))
            gg['local_diag',a,b]=k-h;gg['row',a,b]=r-q;gg['col',a,b]=s-q
        gg={k:q for k,q in gg.items() if q}
        if G:gg['base',j]=z.one
        GG.append(G);L.append(gg)
    need={k for r in GG for k in r};needl={k for r in L for k in r};mod2=mod1=mod0=0
    for k in need:
        if k[0] in ('fo','of','diag'):mod1+=1;mod0-=1
    for a,b in product(range(2),repeat=2):
        N=int(('row',a,b) in needl)+int(('col',a,b) in needl)
        mod2+=N;mod1-=2*N
        if ('off',a,b) in need:
            if N:mod1+=1;mod0-=1
            else:mod2+=1;mod1-=1;mod0-=1
    a,b=tally(GG);p,q=tally(L)
    def polynomial(u):return [[a[0],str(v)] for a,v in sorted(u.to_dict().items())]
    def dump(rows):return [[[k,polynomial(x.numer),polynomial(x.denom)] for k,x in row.items()] for row in rows]
    return dict(role=ax,source_survivors=R,coordinate_rows=J.mask,global_ops=[a,b],moving_ops=[p,q],
                aggregate=[mod2,mod1,mod0],total_poly=[mod2,mod1+p+q,mod0+a+b],dimensions=[len(r) for r in GG],moving_support=[len(r) for r in L],
                fixed_outputs=J.F,ordinary_outputs=J.B,global_rows=dump(GG),local_rows=dump(L),calls=get.cache_info().currsize)

def run():
    t=time.monotonic();L,R=c.basis_pivots(14,3);T=c.E_labels(14)
    out=[]
    for x,Q in ((0,L),(2,R)):
        J=c.Joint([c.E_symbolic(T[i],14) for i in Q],x)
        print('inverse checked',x,round(time.monotonic()-t,1),J.det0,J.det1,flush=True)
        a=scan(J);out.append(a)
        print({p:v for p,v in a.items() if p not in ('global_rows','local_rows','fixed_outputs','ordinary_outputs')},round(time.monotonic()-t,1),flush=True)
        Path('C26-AFFINE-FILL-PLANS.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('total',list(map(sum,zip(*(a['total_poly'] for a in out)))),flush=True)
if __name__=='__main__':run()
