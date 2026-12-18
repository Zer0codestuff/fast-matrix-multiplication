"""Uniform linear ceiling for killing high-degree orbits with B1's free column."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
from sympy import Poly,QQ,Symbol
import json,sys,os
from edge_pair_symbolic_universal import setup
from five_cut_symbolic import K,m,one,zero,vs,row_options,virtual_sum
from certify_symbolic_mixed_pair_kernels import field_rows
from scout_E28_with_B_oblique_crop import B,HERE,circuit
from finite_e20_d13_orbit_kernel import marked
from certify_e20_boundary_completion import canon as label_canon,load_map,key_coords,tag


def run():
    start=perf_counter();f=setup(with_fresh=True);X=load_map();d=19;cwd=os.getcwd();os.chdir(B)
    try:ra=circuit(d,variant='e20',meta=True)
    finally:os.chdir(cwd)
    P=json.load(open(B/'E20-COMPLETION-STRUCTURE-d19.json'));S={marked(T,d,0)[0] for T in ra[-1]};Y=[tag(T,d) for T in P['protected_basis']];assert len(Y)==6
    @memo(None)
    def c(T,u,v):
        Q,H=label_canon(T);H=H.copy()
        u,v=((a,x if x<6 else H.setdefault(x,6+len(H))) for a,x in (u,v));return f(2,Q,u,v)
    @memo(None)
    def b(T,u,v):
        return c(T,u,v)+sum((virtual_sum((*T[1],u[1],v[1]),lambda h:c(T,(a,h),(0,0))*X.get(key_coords((a,h),u,v),zero)) for a in range(2)),zero)
    fixed=[q for q in row_options(2,5) if q!=(0,2)];A=[q for q in row_options(0,5) if q!=(0,0)]
    U=fixed+list(product(range(2),range(6,10)));V=A+list(product(range(2),range(6,10)))
    def lam(T):return [c(T,u,(0,0)) for u in U]
    L=[lam(T) for T in Y];M,_,p0=field_rows(L);assert len(M)==6
    def proj(v):
        v=list(v)
        for h,R in sorted(M.items()):
            c=v[h]
            if c:
                for j,q in R.items():v[j]-=c*q
        return v
    def poles(q,include_zeros=True):
        s=Symbol('m');A=[q.denom]+([q.numer] if include_zeros else []);return {z for p in A for z in Poly(p.as_expr(),s,domain=QQ).ground_roots() if z.q==1 and z>=7}
    assert all(not poles(v) for v in p0)
    R=[];H=Counter()
    for t in sorted(S):
        C=vs(*t[1]);deg=len(C)
        if deg<2:continue
        l=lam(t);p=proj(l);z='zero lambda' if not any(l) else 'protected lambda' if not any(p) else 'free lambda'
        H[deg,z]+=1
        rec=dict(tag=t,degree=deg,status=z)
        if z=='free lambda':
            assert deg==2;u,v=C;w,z=8,9;W=[]
            for i,j in product(range(2),repeat=2):
                for x,y in ((u,v),(v,u)):
                    p=c(t,(i,x),(j,y))-c(t,(i,x),(j,z))-c(t,(i,w),(j,y))+c(t,(i,w),(j,z))
                    if p:W.append((i,x,j,y,str(p)))
            assert W and any(not poles(K.from_expr(__import__('sympy').sympify(w))) for i,x,j,y,w in W),(t,W)
            rec['exclusive_edge_coefficients']=W
        else:
            h=next(((u,v,str(w)) for u,v in product(U,V) if (w:=b(t,u,v)) and not poles(w)),None)
            assert h,(t,z)
            rec['protected_live_witness']=h
        R.append(rec)
        print(len(R),t,rec['status'],'sec',round(perf_counter()-start,1),flush=True)
    print(dict(H),flush=True)
    (HERE/'E20-B1-symbolic-no-quadratic-column-kills.json').write_text(json.dumps(dict(domain='integer d>=13',protected_pivot_coefficients=list(map(str,p0)),counts=[(*t,n) for t,n in H.items()],orbits=R),indent=2)+'\n')
if __name__=='__main__':run()
