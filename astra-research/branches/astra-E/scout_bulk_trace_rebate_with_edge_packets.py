"""Combine the complete edge rebate of the pure-bulk trace with E20's two edge packets."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
from sympy import Matrix
import json,sys
from instantiate_symbolic_sparse import setup,coordinates,form
from five_cut_symbolic_relations import as_tuple
import five_cut_symbolic as z
from rankone_slice_locus_packets import exact_rows
from merge_weighted_pairs_exact import norm,normalize
from scout_E28_with_B_oblique_crop import apply,reduce
from certify_bulk_trace_decomposition import expand_summands,color,correction7,colspace_same
from obstruction_collision_packet_ranks import basis
from audit_E20_four_parameter_pair_kernels import ev
HERE=Path(__file__).resolve().parent


def run(d):
    start=perf_counter();f,_,S,_=setup(d,'a2-final2');R=coordinates(d,S);Ix=[{k:i for i,k in enumerate(r)} for r in R];a=6;b=7
    P=as_tuple(next(x['pivot'] for x in json.load(open(HERE/'five-cut-symbolic-relations.json')) if x.get('factor')==0))
    def y(j,k,a,b,u,v):
        x=z.co(6,j,('bulk_y',(a,b),k),u,v)
        if j==0:x+=(1 if k in (0,3) else -1)*z.co(6,0,P,u,v)/3
        return x
    def grow(j,T,u,v):
        k,ab,ix=T;a,b=ab
        if k=='y':return y(j,ix,a,b,u,v)
        if k=='out':return z.ord_sum((*ab,u[1],v[1]),lambda s:y(j,ix,b,s,u,v) if s not in ab else F(0))
        if k=='in':return z.ord_sum((*ab,u[1],v[1]),lambda s:y(j,ix,s,a,u,v) if s not in ab else F(0))
        if k=='edge' and a>b:
            def sw(u):return u[0],13-u[1] if u[1] in (6,7) else u[1]
            return f(j,(k,(b,a),ix),sw(u),sw(v))
        return f(j,T,u,v)
    @memo(None)
    def L(j,T):
        k=(j+1)%3;w,U=form(grow,T,j,R,S);return {Ix[j][u]*len(R[k])+Ix[k][v]:w*q for u,v,q in U}
    G=[];V=[]
    for x,h in ((a,b),(b,a)):
        for s in range(12):G.append((F(1),[[('edge',(x,h),s),] for _ in range(3)]))
    T=expand_summands(3);Q=[color(T,w) for w in ((0,0,1),(0,0,2),(0,0,0))];U,chosen,H=correction7(Q);ref=colspace_same(U,Q[2]);del Q,T
    same0=defaultdict(list)
    for (j,h,c),w in ref['coefficients']:same0[j,h].append((c,F(w)*(d-8)))
    for x,h in ((a,b),(b,a)):
        for j in range(3):
            for i,(l,r) in enumerate(U):
                k0=chosen[i];left=[('y',(x,h),v) for v in sorted({p for p,q in (l,r)})];right=[('y',(x,h),v) for v in sorted({q for p,q in (l,r)})]
                F0=[None]*3;F0[j]=[(p,F(1)) for p in left];F0[(j+1)%3]=[(p,F(1)) for p in right];F0[(j+2)%3]=[(('out',(x,h),k),F(c)) for k,c in enumerate(H[0][i]) if c]+[(('in',(x,h),k),F(c)) for k,c in enumerate(H[1][i]) if c]+[(('y',(x,h),k),v) for k,v in same0[j,i]]
                V.append(F0)
        if ref['extra_rank1_pairs']:
            j,a0,b0=ref['extra'];F0=[None]*3;F0[j]=[(('y',(x,h),a0),F(1))];F0[(j+1)%3]=[(('y',(x,h),b0),F(1))];F0[(j+2)%3]=[(('y',(x,h),k),v) for k,v in same0[j,len(U)]];V.append(F0)
    A0=[[L(j,gg[0]) for j,gg in enumerate(E)] for w,E in G];A1=[]
    for E in V:
        F0=[]
        for j,Q in enumerate(E):
            v={}
            for t,q in Q:apply(L(j,t),q,v)
            F0.append(v)
        A1.append(F0)
    A=A0+A1
    p=[]
    for j in range(3):
        def rank(Q):
            M=defaultdict(dict)
            for i,c in enumerate(Q):
                for h,v in c[j].items():M[h][i]=v
            W=list(M);T=[[M[h].get(k,F(0)) for k in range(len(Q))] for h in W];J=basis([[ev(v) for v in row] for row in T]);assert len(exact_rows(T)[0])==len(J)
            return [W[i] for i in J]
        b0,b1,b2=[rank(Q) for Q in (A0,A1,A)];print('mode',j,'span edge/rebate/combined',len(b0),len(b1),len(b2),'sec',round(perf_counter()-start,1),flush=True);p.append(dict(mode=j,edge_span=len(b0),rebate_span=len(b1),combined_span=len(b2),selected_rows=b2))
    D={}
    for i,Q in enumerate(A):
        w=F(1);E=[]
        for v in Q:
            if not v:break
            c,U=normalize(v);U,k=norm(tuple(U));w*=c*k;E.append(U)
        if len(E)==3:D[i]=(w,tuple(E))
    H0=reduce(D);print('one-/two-factor local groups',len(D),'to',len(H0),'sec',round(perf_counter()-start,1),flush=True)
    F0=[]
    for j,P0 in enumerate(p):
        ids=P0['selected_rows'];F0.append([[T[j].get(i,F(0)) for i in ids] for T in A]);
    entries=[];cnt=0
    for i,j,k in product(*(range(len(r['selected_rows'])) for r in p)):
        z0=sum(a[i]*b[j]*c[k] for a,b,c in zip(*F0) if a[i] and b[j] and c[k]);
        if z0:entries.append((i,j,k,str(z0)))
        cnt+=1
    print('specific local tensor',len(entries),'/',cnt,'sec',round(perf_counter()-start,1),flush=True)
    (HERE/f'E33-rebate-plus-edge-packet-d{d}.json').write_text(json.dumps(dict(d=d,original_edge_terms=len(A0),adjacent_corrections=len(A1),after_merges=len(H0),factor_spans=p,total_tensor_coefficients=cnt,nonzeros=entries),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
