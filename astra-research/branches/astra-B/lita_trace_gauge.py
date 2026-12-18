"""Trace named LITA coordinate forms, compose embeddings, and share exact primitive signals."""
from pathlib import Path
from fractions import Fraction as F
import gzip,json,sys,math,itertools
import numpy as np
from lita_structured_circuit import ROOT,c,primitive,sparse_eval,compositions,choose
from rectangular_cse import load

class Pool:
    def __init__(self):self.Z=[];self.where={};self.recipe=[];self.preferred=[]
    def use(self,value,recipe):
        z,factor=primitive(value)
        if not z:return None,F(0)
        if z in self.where:return self.where[z],factor
        n=len(self.Z);self.where[z]=n;self.Z.append(dict(z));self.recipe.append(recipe(factor));self.preferred.append(factor)
        return n,factor
    def add(self,i,a,j,b):
        if i is None or not a:return j,b
        if j is None or not b:return i,a
        if i==j:return (i,a+b) if a+b else (None,F(0))
        v=sparse_eval([(i,a),(j,b)],self.Z)
        return self.use(v,lambda k:(i,a/k,j,b/k))

class Sym:
    pool=None
    def __init__(self,num,denominator=1):
        self.x=Sym.pool.use({i:F(a,denominator) for i,a in num.items() if a},lambda z:None)
    @classmethod
    def wrap(cls,x):
        self=object.__new__(cls);self.x=x;return self
    def __bool__(self):return self.x[0] is not None
    def __add__(self,h):return self.wrap(Sym.pool.add(*self.x,*h.x))
    def __sub__(self,h):return self.wrap(Sym.pool.add(*self.x,h.x[0],-h.x[1]))
    def __neg__(self):return self.wrap((self.x[0],-self.x[1]))
    def __mul__(self,h):return self.wrap((self.x[0],self.x[1]*F(h))) if h and self else Sym({})
    __rmul__=__mul__
    def __truediv__(self,h):return self*F(1,h)
    @classmethod
    def sum(cls,forms):
        z=cls({})
        for form in forms:z=z+form
        return z

def trace(original,n):
    pool=Pool();Sym.pool=pool
    for j in range(n*n):
        i,s=pool.use({j:F(1)},lambda x:None);assert i==j and s==1
    old=original._Form
    try:
        original._Form=Sym
        lift=original._Lift(n);t=[]
        for f in (original._triangles,original._ordinary_edges,original._boundary_edges,original._center):
            t+= [tuple(x.x for x in row) for row in f(lift)]
    finally:original._Form=old
    # Compare every traced rank factor against the pinned source in ordinary symbolic mode.
    expected=list(c.square_terms(original,n));assert len(expected)==len(t)
    for row,oracle in zip(t,expected):
        for (i,s),(v,d) in zip(row,oracle):
            assert {j:s*b for j,b in pool.Z[i].items()}=={j:F(x,d) for j,x in v.items()}
    return pool,t

def backwards(recipe,go):
    seen=set(go);stack=list(go)
    while stack:
        i=stack.pop()
        if recipe[i] is None:continue
        a,_,b,_=recipe[i]
        for j in (a,b):
            if j not in seen:seen.add(j);stack.append(j)
    return seen

def realize(pool,traced,E,W,dim,which,n,r):
    target=[i for i,s in traced];needed=backwards(pool.recipe,target)
    p=Pool();memo={};gauge={}
    for i in sorted(needed):
        item=pool.recipe[i]
        if item is None:memo[i]=p.use(E[i],lambda z:None)
        else:
            a,v,b,w=item;x,u=memo[a];y,s=memo[b];memo[i]=p.add(x,v*u,y,w*s)
        j,g=memo[i]
        if j is not None:gauge.setdefault(j,abs(g*pool.preferred[i]))
    Q=[];rawFactor=[]
    for i,s in traced:
        j,g=memo[i];assert j is not None
        Q.append(j);rawFactor.append(g*s)
    needed2=backwards(p.recipe,Q)
    entree=[i for i in sorted(needed2) if p.recipe[i] is None]
    entry=choose([tuple(sorted(p.Z[i].items())) for i in entree],dim)
    solver=0;products=set()
    for i in needed2:
        t=p.recipe[i]
        if t is None:continue
        a,v,b,u=t;solver+=1
        if abs(v)!=1:products.add((a,abs(v)))
        if abs(u)!=1:products.add((b,abs(u)))
    sig=[];termRat=[];magnitudes=[]
    for j,u,w in zip(Q,rawFactor,W):
        z=p.Z[j];d=dict(w);first=min(z);assert first==min(d)
        q=F(z[first],d[first]);assert q and z=={k:q*c for k,c in d.items()}
        sig.append(1 if q>0 else -1);magnitudes.append(abs(q));termRat.append(u*q)
    A=entry['data']['additions']+solver+(r-dim if which==2 else 0)
    S=entry['data']['scalars']+len(products)
    options=[]
    def prices(U):
        T=set();
        for i in needed2:
            if p.recipe[i] is None:continue
            a,c,b,d=p.recipe[i]
            for k,q in [(a,c),(b,d)]:
                m=abs(q*U[i]/U[k])
                if m!=1:T.add((k,m))
        leaves=sum(U[i]!=1 for i in entree)
        return len(T)+leaves
    for tag in ["unit","raw","raw-leaves-unit","small-only","integer-only"]:
        U=dict((i,gauge[i] if tag=="raw" or tag=="raw-leaves-unit" and i not in entree or tag=="small-only" and gauge[i] in (F(1,2),F(2),F(3),F(1,3)) or tag=="integer-only" and gauge[i].denominator==1 else F(1)) for i in needed2)
        options.append(dict(tag=tag,additions=A,scalars=entry['data']['scalars']+prices(U),gauges=[(i,str(U[i])) for i in sorted(needed2)],output_gauges=[str(U[i]*m) for i,m in zip(Q,magnitudes)]))
    def row(x):return [x[0],str(x[1]),x[2],str(x[3])] if x else None
    out=dict(additions=A,scalars=S,physical_entry_circuit=entry,reused_primitives=len(needed2),trace_additions=solver,
         trace_scalars=len(products),gauge_options=options,entry_node_ids=entree,trace_nodes=[(j,row(p.recipe[j])) for j in sorted(needed2)],
         normalized_output_ids=Q,outputs_signs=sig,output_magnitudes=list(map(str,magnitudes)),raw_ratios_to_final=list(map(str,termRat)))
    return out,termRat

def run(name):
    D,r,F0,weights,fl=load(name);m,n,p=D
    with gzip.open(ROOT/'recipes.json.gz','rt') as f:recipe=json.load(f)[fl]
    N=recipe['n'];assert N%2==0 and len(recipe['steps'])==1
    step=recipe['steps'][0];axis,coord,mode=step['cut'];assert mode=='row'
    a,b=(axis-1)%3,axis
    raw=c.read_lita(ROOT/'.local/ref/lita.py');old=c.square(raw,N);A,B=c.basis(N//2)
    cut,_=old.cut(axis,coord,mode,step['pivots']);assert cut.shape==(m,n,p) and cut.rank==r
    H=old.factors[b];select=H[step['pivots']]
    cols=c.independent_columns(H[step['pivots'],coord,:]);den,inv=c.scaled_inverse(H[step['pivots'],coord,:][:,cols])
    bridge=inv@select.reshape(len(cols),N*N)
    pool,T=trace(raw,N);alive=[T[int(i)] for i in cut.ids]
    ans=[];rat=[]
    for t in range(3):
        m0,n0=cut.factors[t].shape[1:];E=[]
        for i in range(N):
            for j in range(N):
                if t==a and j==coord:E.append({})
                elif t==b and i==coord:
                    if j not in cols:E.append({});continue
                    row=bridge[cols.index(j)]
                    E.append({u*n0+v:-F(int(row[i0*N+v]),den) for u,i0 in enumerate(k for k in range(N) if k!=coord)
                            for v in range(N) if row[i0*N+v]})
                elif t==a:E.append({i*n0+j-int(j>coord):F(1)})
                elif t==b:E.append({(i-int(i>coord))*n0+j:F(1)})
                else:E.append({i*n0+j:F(1)})
        result,q=realize(pool,[row[t] for row in alive],compositions(E,A,B),F0[t],m0*n0,t,N,r)
        ans.append(result);rat.append(q)
        print(t,[(x['tag'],x['additions'],x['scalars']) for x in result['gauge_options']],flush=True)
    assert all(rat[0][j]*rat[1][j]*rat[2][j]==weights[j] for j in range(r))
    meta=json.loads(Path(f'META-FOREST-{name}.json').read_text())
    old=json.loads(Path(f'TWO-PARENTS-{name}.json').read_text())
    groups=[x['gauge_options']+[dict(tag='existing',additions=min(z['total'],y['total']),scalars=0,output_gauges=['1']*r)] for x,y,z in zip(ans,meta['variants'],old['variants'])]
    best=(10**9,(),0)
    for chosen in itertools.product(*groups):
        nweight=sum(abs(w/(F(a)*F(b)*F(c)))!=1 for w,a,b,c in zip(weights,*(x['output_gauges'] for x in chosen)))
        estimate=nweight+sum(x['additions']+x['scalars'] for x in chosen)
        best=min(best,(estimate,tuple(x['tag'] for x in chosen),nweight))
    wnum=sum(abs(x)!=1 for x in weights)
    out=dict(format=D,rank=r,source=fl,trace_total_nodes=len(pool.Z),weight_scalings=wnum,
             best_linear_mix=best[0],choices=best[1],adjusted_weight_count=best[2],all_unit_traced_linear=wnum+sum(x['additions']+x['scalars'] for x in ans),
             prior_meta=meta['best'],slots=ans)
    Path(f'LITA-GAUGE-{name}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print({k:v for k,v in out.items() if k!='slots'},flush=True)
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else '13x14x14')
