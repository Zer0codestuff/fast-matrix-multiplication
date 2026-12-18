"""Exact reuse of 4*m*(m-1) projected LITA y variables in all ordinary triangles."""
from collections import Counter
from fractions import Fraction as F
from itertools import product,permutations
from math import prod
from pathlib import Path
from time import perf_counter
import gzip,json
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from replay_global_pair_kernel import remaining
from E20_orbit_linear_evaluator import Leg
from instantiate_symbolic_sparse import setup,coordinates,form,native
from five_cut_symbolic import decode,co
from five_cut_symbolic_relations import as_tuple
from five_cut_transport import labels,symbolic
HERE=Path(__file__).resolve().parent

def calc(d):
    f,kill,delta,rawnew=setup(d,'a2-final2')
    R=coordinates(d,delta);ri=[{v:i for i,v in enumerate(r)} for r in R];S=set(range(6,d));F0={}
    P=as_tuple(next(x['pivot'] for x in json.load(open(HERE/'five-cut-symbolic-relations.json')) if x.get('factor')==0))
    def yy(j,T,u,v):
        x=f(j,T,u,v)
        if j==0:x+=(1 if T[2] in (0,3) else -1)*co(6,0,P,u,v)/3
        return x
    for j,k in product(range(3),range(4)):F0[j,k]=form(yy,('bulk_y',(6,7),k),j,R,delta)
    Y={}
    for u,v in permutations(sorted(S),2):
        alias={6:u,7:v};alias.update(zip(range(8,d),sorted(S-{u,v})))
        for j,k in product(range(3),range(4)):
            w,g=F0[j,k];flat=native(ri,alias,j,g)[1:]
            Y[j,k,u,v]=(w,dict(zip(flat[::2],flat[1::2])))
    tags=[(q,symbolic(q,d)) for q in labels(d) if decode(symbolic(q,d)) not in kill]
    return Y,R,tags+[(('C17',(),(j,)),None) for j in range(len(rawnew))]

def expansion(t,j):
    typ,(i,h,k),(b,)=t;i+=1;h+=1;k+=1
    if typ=='triangle_cube':
        return [(b,i,h,1),(b,h,k,1),(b,k,i,1)]
    a,c=(2,1) if b==0 else (1,2)
    if j==0:return [(a,h,k,1),(c,k,i,1),(b,i,h,-1)]
    if j==1:return [(a,i,h,1),(c,h,k,1),(b,k,i,-1)]
    return [(a,k,i,1),(c,i,h,1),(b,h,k,-1)]

def run():
    time0=perf_counter();d=27;Y,RC,T=calc(d);R=remaining(d)
    L=[Leg(R[j],R[(j+1)%3],d) for j in range(3)];K=[set() for _ in L];G=Counter();sample=Counter();consumed=Counter();new_mul=Counter();superseded=Counter();total=Counter();term_count=0;z=0
    p=HERE/'49x54x53_m60246_Q_orbit_native_a2-final2.txt.gz'
    used=set()
    with gzip.open(p,'rt') as s:
        shape,n=load(s);assert tuple(map(len,RC))==shape and len(T)==n
        for i,E in enumerate(s):
            t,_=T[i];w,V=read(E);A=set(t[1])&L[0].Q
            ordinary_triangle=len(A)==3 and t[0].startswith('triangle')
            if ordinary_triangle:
                ratios=[];term_count+=1
                for j,F0 in enumerate(V):
                    W=Counter()
                    for c,a,b,v in expansion(t,j):
                        id=(j,c,a,b);used.add(id);u,L0=Y[id]
                        z0=-v if j==0 and t[2][0]==3 else v
                        for q,r in L0.items():W[q]+=u*z0*r
                    W={q:v for q,v in W.items() if v}
                    assert set(W)==set(q for q,r in F0),(i,t,j)
                    q,r=F0[0];rr=W[q]/r
                    assert all(W[q]==r*rr for q,r in F0),(i,t,j)
                    ratios.append(rr);superseded[j]+=len(F0)-1
                assert prod(ratios)==w,(i,t,ratios,w)
            else:
                for j,F0 in enumerate(V):
                    C=L[j].form(F0,A);K[j].update(C);G[j]+=len(C)-1;new_mul[j]+=sum(abs(c)>1 for c in C.values())
    for j,k,u,v in sorted(used):
        w,F0=Y[j,k,u,v];A={u-1,v-1};C=L[j].form(sorted(F0.items()),A);K[j].update(C);consumed[j]+=len(C)-1
        new_mul[j]+=sum(abs(c)>1 for c in C.values())+(abs(w)!=1)
    records=[]
    for j in range(3):
        prep,U=L[j].precompute(K[j]);r=dict(mode=j,non_triangle_additions=G[j],projected_y_forms=sum(i[0]==j for i in used),
            projected_y_additions=consumed[j],assemblies=2*term_count, precompute_additions=prep,
            total=G[j]+consumed[j]+2*term_count+prep,primitive_triangle_additions=superseded[j],nonunit_form_scalars=new_mul[j])
        records.append(r);print(r,flush=True)
    total=sum(r['total'] for r in records)+n-shape[0]*shape[2]
    print('forms plus transposed output',total, 'exactly matched triangle terms',term_count,'seconds',round(perf_counter()-time0,1),flush=True)
    (HERE/'d27-E20-shared-triangle-linear-evaluator.json').write_text(json.dumps(dict(shape=shape,products=n,exact_checked_triangles=term_count,
       additions_total_with_output_transposed=total,mode_results=records,seconds=round(perf_counter()-time0,1)),indent=2))
if __name__=='__main__':run()
