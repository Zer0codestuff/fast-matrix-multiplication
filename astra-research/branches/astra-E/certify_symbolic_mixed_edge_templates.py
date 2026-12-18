"""Prove the eight swap-closed mixed edge/triangle deformations in Q(m)."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
import json
import five_cut_symbolic as z
from five_cut_symbolic import K,decode
from edge_pair_symbolic_universal import setup
from partial_chain_symbolic import terminal_coords
from orbit_dependency_transport import active_order
from scout_one_vertex_pair_kernels import trace_post_e20
HERE=Path(__file__).resolve().parent

def run():
    t0=perf_counter();f=setup();d0=27;L=trace_post_e20(d0);S=json.load(open(HERE/'d27-mixed-edge-raw-form-template-candidates.json'));out=[];recipes=[]
    def switch(u):return u[0],13-u[1] if u[1] in (6,7) else u[1]
    @memo(None)
    def coeff(i,j,u,v):
        raw,tag=L[i];T=decode(tag);o=active_order(raw,d0)
        assert set(o)=={5,6}
        if tuple(o)==(6,5):u,v=switch(u),switch(v)
        return f(j,T,u,v)
    @memo(None)
    def template(i):
        raw,tag=L[i];typ,v,slot=raw
        V=tuple(-1 if k==d0 else 5 if k==d0-1 else k if k<5 else k+1 for k in v)
        return typ,V,slot[0]
    def q0(w):
        a,b=w.numerator,w.denominator
        return K(a)/b
    for z0,E in enumerate(S['candidate_directions']):
        common=abs(F(E[0]['relation'][0][1]));C=[]
        for r in E:
            i,j=r['term'],r['mode'];A=[(k,q0(F(w)/common)) for k,w in r['relation']]
            assert all(x in (1,-1) for k,x in A)
            C.append((i,j,A))
        B=[]
        for j in range(3):
            M={};Q=[];components=[]
            for i,k,A in C:
                components.append(A if j==k else [(i,z.one)])
            for u,v in terminal_coords(('edge',(6,7),0),j,[set(),set(),{(0,2)}]):
                y=[sum((x*coeff(i,j,u,v) for i,x in Q0),z.zero) for Q0 in components]
                V=y.copy()
                for r,b0 in sorted(M.items()):
                    q=V[r]
                    if q:V=[x-q*y for x,y in zip(V,b0)]
                p=next((k for k,x in enumerate(V) if x),None)
                if p is None:continue
                q=V[p];M[p]=[x/q for x in V];Q.append(y)
            B.append(Q)
        checks=0;bad=0;first=None
        for X,Y,Z in product(*B):
            r=sum((a*b*c for a,b,c in zip(X,Y,Z) if a and b and c),z.zero)
            if r:
                bad+=1
                if first is None:first=str(r)
            checks+=1
        obj=dict(direction=z0,terms=len(C),spans=list(map(len,B)),checks=checks,failures=bad,first_nonzero=first)
        print(obj,'sec',round(perf_counter()-t0,1),flush=True);out.append(obj)
        recipes.append(dict(direction=z0,terms=[dict(term=template(i),mode=j,form=[[template(k),str(w)] for k,w in A]) for i,j,A in C]))
    (HERE/'mixed-edge-swap-closed-symbolic-certification.json').write_text(json.dumps(dict(domain_proposed='integer d>=8, subject to all residuals zero',
          results=out,recipes=recipes),indent=2))
if __name__=='__main__':run()
