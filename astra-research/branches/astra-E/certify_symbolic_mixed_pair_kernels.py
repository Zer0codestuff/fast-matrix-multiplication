"""Parametric exact pair independence on the local 8-degree mixed edge family."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
from sympy import Poly,QQ,symbols
import json
import five_cut_symbolic as z
from five_cut_symbolic import K,decode,eval_at
from edge_pair_symbolic_universal import setup
from partial_chain_symbolic import terminal_coords
from orbit_dependency_transport import active_order
from scout_one_vertex_pair_kernels import trace_post_e20
from obstruction_collision_packet_ranks import P,basis
HERE=Path(__file__).resolve().parent

def field_rows(rows,n=None):
    M={};selected=[];piv=[]
    for r,V in enumerate(rows):
        U=dict((i,v) for i,v in enumerate(V) if v) if not isinstance(V,dict) else dict(V)
        while U:
            k=min(U);x=U[k]
            if k not in M:
                M[k]={i:v/x for i,v in U.items()};selected.append(r);piv.append(x);break
            for i,v in M[k].items():
                q=U.get(i,z.zero)-x*v
                if q:U[i]=q
                else:U.pop(i,None)
    return M,selected,piv

def ev(v):
    q=eval_at(v,21);return int(q.numerator)*pow(int(q.denominator),-1,P)%P

def certified_kernel(rows,n):
    V=[[ev(r.get(i,z.zero)) for i in range(n)] for r in rows];ids=basis(V)
    M,_,pivs=field_rows([rows[k] for k in ids]);assert len(M)==len(ids)
    K0=[]
    for j in sorted(set(range(n))-set(M)):
        a={j:z.one}
        for i,E in sorted(M.items(),reverse=True):
            r=-sum((v*a[q] for q,v in E.items() if q!=i and q in a),z.zero)
            if r:a[i]=r
        K0.append(a)
    for k,W in enumerate(rows):
        assert all(not sum((v*u.get(i,z.zero) for i,v in W.items() if i in u),z.zero) for u in K0),(k,n)
    return K0,pivs,len(ids)

def run():
    t0=perf_counter();f=setup();d0=27;L=trace_post_e20(d0);S=json.load(open(HERE/'d27-mixed-edge-raw-form-template-candidates.json'));I=S['raw_ids'];G={i:k for k,i in enumerate(I)}
    sign=[]
    for W in S['candidate_directions']:
        c=abs(F(W[0]['relation'][0][1]));c=K(c.numerator)/c.denominator
        sign.append({G[r['term']]:(r['mode'],[(G[t],z.K.from_expr(__import__('sympy').sympify(w))/c) for t,w in r['relation']]) for r in W})
    @memo(None)
    def coeff(i,j,u,v):
        raw,tag=L[I[i]];T=decode(tag);o=active_order(raw,d0)
        if tuple(o)==(6,5):
            def sw(u):return u[0],13-u[1] if u[1] in (6,7) else u[1]
            u,v=sw(u),sw(v)
        return f(j,T,u,v)
    R=[];rr=[]
    for j in range(3):
        W=list(terminal_coords(('edge',(6,7),0),j,[set(),set(),{(0,2)}]));Z=[[coeff(i,j,u,v) for i in range(len(I))] for u,v in W]
        M,B,p=field_rows(Z);R.append([Z[i] for i in B]);rr+=p
        print('factor symbolic spans',j,len(B),'sec',round(perf_counter()-t0,1),flush=True)
    loc={L[i][0]:G[i] for i in I};swap=[]
    for i in I:
        t,V,s=L[i][0];V=tuple(11-u if u in (5,6) else u for u in V);q=loc.get((t,V,s))
        if q is None and t=='triangle_cube':q=next(loc[t,V[k:]+V[:k],s] for k in range(3) if (t,V[k:]+V[:k],s) in loc)
        assert q is not None;swap.append(q)
    out=[]
    for j in range(3):
        a,b=(j+1)%3,(j+2)%3;A=R[a];B=R[b];aux=[]
        for l,V in enumerate(sign):
            for i,(r,U) in V.items():
                if r!=j:aux.append((l,i,r,U))
        W=[]
        for A0,B0 in product(A,B):
            U=[a*b for a,b in zip(A0,B0)]
            for l,i,r,Q in aux:
                C=A0 if r==a else B0;s=sum((w*C[k] for k,w in Q),z.zero);U.append(s*(B0[i] if r==a else A0[i]))
            W.append({k:x for k,x in enumerate(U) if x})
        n=len(I);l=len(aux);w0=[{i:v for i,v in u.items() if i<n} for u in W];wa=[{i-n:v for i,v in u.items() if i>=n} for u in W]
        K0,p0,r0=certified_kernel(w0,n);assert not K0
        K1,p1,r1=certified_kernel(wa,l)
        K2,p2,r2=certified_kernel(W,n+l);poles=p0+p1+p2
        # Orbit sums under the swap of the two active ordinary vertices.
        by={(q,i,r):k for k,(q,i,r,U) in enumerate(aux)};sw=[]
        for k,(q,i,r,U) in enumerate(aux):
            h=by[q^4,swap[i],r]
            _,_,_,V=aux[h]
            def values(Y):return [sum((w*D[z0] for z0,w in Y),z.zero) for D in R[r]]
            X,Y=values([(swap[z0],w) for z0,w in U]),values(V)
            g=1 if X==Y else -1
            assert X==[g*v for v in Y],(j,k,h)
            if k<h:sw.append((k,h,g))
        assert len(sw)*2==len(aux)
        Wsym=[{k:x for k,(i,h,g) in enumerate(sw) if (x:=u.get(i,z.zero)+g*u.get(h,z.zero))} for u in wa]
        K3,p4,r3=certified_kernel(Wsym,len(sw));poles+=p4
        Z=[{i:v for i,v in K0.items() if i<n} for K0 in K2]
        M,cols,p3=field_rows(Z);poles+=p3
        assert len(cols)==r0+r1-r2
        # The variation vanishes as an actual Q(m) pair tensor for each
        # coefficient vector in the old overlap projection.
        count=0
        for k in cols:
            v=Z[k]
            for w in W:
                for z0 in range(len(sign)):
                    q=sum((w.get(n+l0,z.zero)*v.get(i,z.zero) for l0,(l1,i,r,U) in enumerate(aux) if l1==z0),z.zero)
                    assert not q,(j,k,z0,q)
                    count+=1
        Y=[{i:v.get(i,z.zero)+v.get(swap[i],z.zero) for i in set(v)|set(swap[i] for i in v)} for v in Z]
        M0,B0,p4=field_rows([dict((i,x) for i,x in u.items() if x) for u in Y]);poles+=p4
        # Constancy down to m=2: recording all integer poles/zeros of the
        # exhibited ranks provides a necessary domain audit.
        q=symbols('m');bad=set();deg=0
        for v in poles:
            for u in (v.numer,v.denom):
                F0=Poly(u.as_expr(),q,domain=QQ);deg=max(deg,F0.degree())
                bad.update(str(x) for x in F0.ground_roots() if x.q==1 and x>=2)
        data=dict(mode=j,old_rank=r0,variation_rank=r1,swap_invariant_variation_rank=r3,combined_rank=r2,overlap=len(cols),swap_invariant_overlap=len(B0),exact_correction_zero_checks=count,
                  integer_exception_candidates=sorted(bad),highest_pivot_degree=deg)
        out.append(data);print(data,'seconds',round(perf_counter()-t0,1),flush=True)
    (HERE/'mixed-edge-swap-closed-symbolic-pair-kernel-certification.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run()
