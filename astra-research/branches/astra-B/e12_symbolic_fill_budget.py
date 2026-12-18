"""Tighter E12 fill budgets from exact supports in Q(m), using E's read-only checker."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product
import sys,json,time
from pathlib import Path
E=Path('../astra-E').resolve();sys.path.insert(0,str(E))
import five_cut_symbolic as z


def key(c):
 return min(str(c),str(-c))

def tally(rows):
 adds=sum(max(0,len(row)-1) for row in rows)
 sc={(sig,key(c)) for row in rows for sig,c in row.items() if c!=z.one and c!=-z.one}
 return adds,len(sc)


def scan(cut, with_plan=False, survivor_axes=None):
 role=cut.y;state=cut.h;axis=role if cut.row else (role+1)%3
 fr=z.row_options(role,state);fc=z.row_options((role+1)%3,state)
 if survivor_axes is not None:fr,fc=survivor_axes
 if getattr(cut,'r',None) is not None:
    if cut.row:fr=[q for q in fr if q!=cut.coord]
    else:fc=[q for q in fc if q!=cut.coord]
 @lru_cache(None)
 def get(out,u,v):
    a,b,p=cut.bridge(u,v)
    t,j=out
    if j<6:return -a[cut.fixed.index(out)]
    if getattr(cut,'r',None) is not None:
       return -b.get(j,b[p])[cut.colours.index(t)] if t in cut.colours else z.zero
    return -b.get(j,b[p])[t]
 def stationary(k,i=None):
    row={};out=(k,i) if i is not None else k
    for u,v in product(fr,fc):row['ff',u,v]=get(out,u,v)
    j=7 if i is not None else 6
    for u,b in product(fr,range(2)):row['fo',u,b]=get(out,u,(b,j))
    for a,v in product(range(2),fc):row['of',a,v]=get(out,(a,j),v)
    for a,b in product(range(2),repeat=2):
       row['diag',a,b]=get(out,(a,j),(b,j));row['off',a,b]=get(out,(a,j),(b,j+1))
    return {p:y for p,y in row.items() if y}
 def moving(a):
    u=(a,6);g=stationary(a,6);local={}
    for f,b in product(fr,range(2)):local['input',f,(b,6)]=get(u,f,(b,6))-get(u,f,(b,7))
    for b,f in product(range(2),fc):local['input',(b,6),f]=get(u,(b,6),f)-get(u,(b,7),f)
    for b,c in product(range(2),repeat=2):
       q=get(u,(b,7),(c,8));r=get(u,(b,6),(c,7));s=get(u,(b,7),(c,6));h=get(u,(b,7),(c,7));k=get(u,(b,6),(c,6))
       local['diag_local',b,c]=k-h;local['row',b,c]=r-q;local['col',b,c]=s-q
    local={p:q for p,q in local.items() if q}
    if g:local['base',a]=z.one
    return g,local
 G=[stationary(k) for k in cut.fixed];M=[moving(a) for a in range(2)];G.extend(g for g,l in M);L=[l for g,l in M]
 gA,gS=tally(G);lA,lS=tally(L);need={k for row in G for k in row};needed_l={k for row in L for k in row};aa,bb,cc=0,0,0
 # Signed integer polynomial a*m^2+b*m+c counting the aggregate construction.
 for k in need:
    if k[0] in ('fo','of','diag'):bb+=1;cc-=1
 for a,b in product(range(2),repeat=2):
    needr=('row',a,b) in needed_l;needc=('col',a,b) in needed_l;globaloff=('off',a,b) in need
    for t0 in (needr,needc):
        if t0:aa+=1;bb-=2
    if globaloff:
       if needr or needc:bb+=1;cc-=1
       else:aa+=1;bb-=1;cc-=1
 ans=dict(stage=state,role=role,axis=axis,row=cut.row,coordinate=cut.coord,moving_global_nonzeros=[len(r) for r in G[-2:]],fixed_nonzeros=[len(r) for r in G[:-2]],
          local_nonzeros=[len(r) for r in L],global_additions=gA,global_scalars=gS,per_vertex_additions=lA,per_vertex_scalars=lS,
          aggregate_addition_poly=[aa,bb,cc],total_linear_poly=[aa,bb+lA+lS,cc+gA+gS],coefficient_calls=get.cache_info().currsize)
 assert all(len(r)<=200 for r in G) and all(len(r)<=61 for r in L)
 if with_plan:
    def scalar(p):return [[a[0],str(v)] for a,v in sorted(p.to_dict().items())]
    def dump(rows):return [[[sig,scalar(c.numer),scalar(c.denom)] for sig,c in row.items()] for row in rows]
    ans['plan']=dict(fixed=cut.fixed,global_rows=dump(G),local_rows=dump(L))
 return ans

if __name__=='__main__':
 t=time.monotonic();z.raw=lru_cache(360000)(z.raw.__wrapped__);z.init(5);out=[]
 for cut in z.cuts:
    r=scan(cut);out.append(r);print(r,round(time.monotonic()-t,1),flush=True)
    Path('E12-SYMBOLIC-FILL-BUDGET.json').write_text(json.dumps(out,indent=2)+'\n')
 P=[sum(x['total_linear_poly'][i] for x in out) for i in range(3)];print('all cuts total polynomial in m',P,flush=True)
